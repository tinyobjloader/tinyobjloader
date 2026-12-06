namespace TobjPhys

inductive Kind where
  | gravity | body | mass | material | collider | joint | limit
  | jointDynamics | drive | mimic | filter | pair
  deriving DecidableEq, Repr

def keyword : Kind → String
  | .gravity => "phys_gravity"
  | .body => "phys_body"
  | .mass => "phys_mass"
  | .material => "phys_material"
  | .collider => "phys_collider"
  | .joint => "phys_joint"
  | .limit => "phys_limit"
  | .jointDynamics => "phys_joint_dynamics"
  | .drive => "phys_drive"
  | .mimic => "phys_mimic"
  | .filter => "phys_filter"
  | .pair => "phys_pair"

def kinds : List Kind :=
  [.gravity, .body, .mass, .material, .collider, .joint, .limit,
   .jointDynamics, .drive, .mimic, .filter, .pair]

def rank (k : Kind) : Nat := (kinds.idxOf k)

structure Record where
  kind : Kind
  args : List String
  deriving DecidableEq, Repr

def tokens (line : String) : List String :=
  let content := ((line.splitOn "#").headD "")
  ((content.replace "\t" " ").replace "\r" "").splitOn " " |>.filter (! ·.isEmpty)

def recordArity (kind : Kind) (args : List String) : Bool :=
  let n := args.length
  match kind with
  | .gravity => n == 3
  | .body => n == 9
  | .mass => n == 11
  | .material => n == 4
  | .collider =>
    match args[3]? with
    | some "triangle" | some "hull" => n == 6
    | some "plane" => n == 11
    | some "sphere" => n == 12
    | some "capsule" | some "cylinder" => n == 13
    | some "box" => n == 14
    | _ => false
  | .joint => n == 18
  | .limit | .jointDynamics => n == 5
  | .drive => n == 10
  | .mimic => n == 4
  | .filter => n == 1
  | .pair => n == 3

def parseLine (line : List String) : Option Record := do
  let kw :: args := line | none
  let kind ← kinds.find? (fun k => keyword k == kw)
  if !recordArity kind args then none else
    let args := match kind, args with
      | .pair, a :: b :: rest => if b < a then b :: a :: rest else args
      | _, _ => args
    some ⟨kind, args⟩

def key (r : Record) : List String :=
  match r.kind with
  | .gravity | .filter => []
  | .pair => r.args.take 2
  | _ => r.args.take 1

def references (rows : List Record) (r : Record) : Bool :=
  let has := fun kind id => rows.any (fun row => row.kind == kind && row.args[0]? == some id)
  let arg := fun i => r.args[i]?.getD ""
  let opt := fun kind id => id == "-" || has kind id
  match r.kind with
  | .body => arg 1 != "dynamic" || has .mass (arg 0)
  | .mass => has .body (arg 0)
  | .collider => opt .body (arg 1) && opt .material (arg 2)
  | .joint => arg 1 != arg 2 && opt .body (arg 1) && opt .body (arg 2)
  | .limit | .jointDynamics => has .joint (arg 0)
  | .drive => has .joint (arg 1)
  | .mimic => has .joint (arg 0) && has .joint (arg 1)
  | .pair => arg 0 != arg 1 && has .collider (arg 0) && has .collider (arg 1)
  | _ => true

def parse (text : String) : Option (List Record) := do
  let version :: lines := (text.splitOn "\n").map tokens |>.filter (! ·.isEmpty) | none
  if version != ["phys_version", "1"] then none else
    let rows ← lines.mapM parseLine
    let keys := rows.map (fun r => (r.kind, key r))
    if keys.eraseDups.length != keys.length || !(rows.all (references rows)) then none
    else some (rows.mergeSort (fun a b => rank a.kind < rank b.kind || (a.kind == b.kind && compare (key a) (key b) != .gt)))

def write (rows : List Record) : String :=
  "phys_version 1\n" ++ String.join (rows.map fun r =>
    String.intercalate " " (keyword r.kind :: r.args) ++ "\n")

#guard (parse "phys_version 1\nphys_mass missing 1 0 0 0 1 1 1 0 0 0\n").isNone
#guard (parse "phys_version 2\n").isNone
#guard (parse "phys_version 1\nphys_filter all\nphys_gravity 0 0 0\n").map write ==
  some "phys_version 1\nphys_gravity 0 0 0\nphys_filter all\n"

end TobjPhys

def main (args : List String) : IO UInt32 := do
  let [path] := args | return 2
  let input ← IO.FS.readFile path
  match TobjPhys.parse input with
  | none => return 1
  | some rows =>
    IO.print (TobjPhys.write rows)
    return 0
