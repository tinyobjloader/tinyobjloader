/-
Structural model of the OBJ physics format (phys-obj.md), normative for
tobj_phys.c. Numbers are checked against the decimal grammar only: finiteness,
unit quaternions, inertia and bound order are numeric rules left to the C
reader. `formal/Phys/diff.py` compares this model with the C reader.
-/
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

def rank (k : Kind) : Nat := kinds.idxOf k

structure Record where
  kind : Kind
  args : List String
  deriving DecidableEq, Repr

/-! ## Tokens -/

def tokens (line : String) : List String :=
  let content := (line.splitOn "#").headD ""
  ((content.replace "\t" " ").replace "\r" "").splitOn " " |>.filter (! ·.isEmpty)

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
def isAlpha (c : Char) : Bool := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

/-- `[A-Za-z_][A-Za-z0-9_.-]*` -/
def isIdent (s : String) : Bool :=
  match s.toList with
  | c :: cs => (isAlpha c || c == '_') &&
      cs.all (fun c => isAlpha c || isDigit c || c == '_' || c == '.' || c == '-')
  | [] => false

def isRef (s : String) : Bool := s == "-" || isIdent s

/-- `[+-]?([0-9]+(\.[0-9]*)?|\.[0-9]+)([eE][+-]?[0-9]+)?` (subd-obj.md). -/
def isDecimal (s : String) : Bool :=
  let unsign : List Char → List Char
    | '+' :: t | '-' :: t => t
    | t => t
  let (int, rest) := (unsign s.toList).span isDigit
  let (frac, rest) := match rest with
    | '.' :: t => t.span isDigit
    | t => ([], t)
  let mantissa := !int.isEmpty || !frac.isEmpty
  let exponent := match rest with
    | [] => true
    | 'e' :: t | 'E' :: t =>
      let (ds, tail) := (unsign t).span isDigit
      !ds.isEmpty && tail.isEmpty
    | _ => false
  mantissa && exponent

/-- Relative path of single forward-slash segments, no `..` and no empty segment. -/
def isPath (s : String) : Bool :=
  s != "-" && !s.isEmpty &&
  s.toList.all (fun c => 32 < c.toNat && c.toNat < 127 && c != '\\' && c != ':') &&
  (s.splitOn "/").all (fun seg => !seg.isEmpty && seg != "..")

def nums (args : List String) : Bool := args.all isDecimal
def optNums (args : List String) : Bool := args.all (fun a => a == "-" || isDecimal a)

/-! ## Records -/

def shapeDims : String → Option Nat
  | "plane" => some 0
  | "sphere" => some 1
  | "capsule" | "cylinder" => some 2
  | "box" => some 3
  | _ => none

def jointTypes : List String := ["fixed", "revolute", "prismatic", "spherical", "free", "distance"]

/-- Arity, enum tokens, ID grammar and `-` positions of one record. -/
def wellFormed (kind : Kind) (args : List String) : Bool :=
  match kind, args with
  | .gravity, g => g.length == 3 && nums g
  | .body, id :: mode :: pose =>
    isIdent id && ["static", "kinematic", "dynamic"].contains mode &&
    pose.length == 7 && nums pose
  | .mass, id :: v => isIdent id && v.length == 10 && nums v
  | .material, id :: v => isIdent id && v.length == 3 && nums v
  | .collider, id :: owner :: mat :: shape :: rest =>
    isIdent id && isRef owner && isRef mat &&
    if shape == "triangle" || shape == "hull" then
      match rest with
      | [asset, obj] => (asset == "-" || isPath asset) && isIdent obj
      | _ => false
    else match shapeDims shape with
      | some d => rest.length == 7 + d && nums rest
      | none => false
  | .joint, id :: b0 :: b1 :: type :: poses =>
    isIdent id && isRef b0 && isRef b1 && jointTypes.contains type &&
    poses.length == 14 && nums poses
  | .limit, id :: v => isIdent id && v.length == 4 && optNums v
  | .jointDynamics, id :: v => isIdent id && v.length == 4 && nums v
  | .drive, id :: joint :: v =>
    isIdent id && isIdent joint && v.length == 8 &&
    nums (v.take 4) && optNums (v.drop 4)
  | .mimic, id :: src :: v => isIdent id && isIdent src && v.length == 2 && nums v
  | .filter, [mode] => mode == "all" || mode == "listed"
  | .pair, [a, b, action] =>
    isIdent a && isIdent b && a != b && (action == "allow" || action == "exclude")
  | _, _ => false

/-- Pairs are unordered: store the smaller collider ID first. -/
def normalize : Kind → List String → List String
  | .pair, a :: b :: rest => if b < a then b :: a :: rest else a :: b :: rest
  | _, args => args

def parseLine (line : List String) : Option Record := do
  let kw :: args := line | none
  let kind ← kinds.find? (fun k => keyword k == kw)
  if wellFormed kind args then some ⟨kind, normalize kind args⟩ else none

def key (r : Record) : List String :=
  match r.kind with
  | .gravity | .filter => []
  | .pair => r.args.take 2
  | _ => r.args.take 1

def keyOf (r : Record) : Kind × List String := (r.kind, key r)

/-- Canonical order: kind rank, then key. -/
def le (a b : Record) : Bool :=
  rank a.kind < rank b.kind || (a.kind == b.kind && compare (key a) (key b) != .gt)

/-! ## Cross-record rules -/

def arg (r : Record) (i : Nat) : String := r.args[i]?.getD ""

def find (rows : List Record) (kind : Kind) (id : String) : Option Record :=
  rows.find? (fun row => row.kind == kind && row.args[0]? == some id)

def has (rows : List Record) (kind : Kind) (id : String) : Bool :=
  (find rows kind id).isSome

def jointType (rows : List Record) (id : String) : Option String :=
  (find rows .joint id).map (arg · 3)

def scalar (rows : List Record) (id : String) : Bool :=
  match jointType rows id with
  | some "revolute" | some "prismatic" => true
  | _ => false

def valid (host : Bool) (rows : List Record) (r : Record) : Bool :=
  let opt := fun kind id => id == "-" || has rows kind id
  match r.kind with
  | .body => arg r 1 != "dynamic" || has rows .mass (arg r 0)
  | .mass => has rows .body (arg r 0)
  | .collider =>
    opt .body (arg r 1) && opt .material (arg r 2) &&
    !(arg r 3 == "plane" && ((find rows .body (arg r 1)).map (arg · 1)) == some "dynamic") &&
    (host || r.args.length != 6 || arg r 4 != "-")
  | .joint => arg r 1 != arg r 2 && opt .body (arg r 1) && opt .body (arg r 2)
  | .limit =>
    scalar rows (arg r 0) ||
    (jointType rows (arg r 0) == some "distance" && arg r 3 == "-" && arg r 4 == "-")
  | .jointDynamics | .drive =>
    scalar rows (arg r (if r.kind == .drive then 1 else 0))
  | .mimic =>
    scalar rows (arg r 0) && has rows .joint (arg r 1) &&
    jointType rows (arg r 0) == jointType rows (arg r 1)
  | .pair => has rows .collider (arg r 0) && has rows .collider (arg r 1)
  | _ => true

/-- Following mimic sources from `j` ends within `fuel` steps. -/
def settles (rows : List Record) : Nat → String → Bool
  | 0, _ => false
  | fuel + 1, j =>
    match find rows .mimic j with
    | none => true
    | some m => settles rows fuel (arg m 1)

def acyclic (rows : List Record) : Bool :=
  rows.all (fun r => r.kind != .mimic || settles rows (rows.length + 1) (arg r 0))

/-! ## Documents -/

def check (host : Bool) (rows : List Record) : Option (List Record) :=
  if ((rows.mergeSort le).map keyOf).Nodup ∧
      (rows.mergeSort le).all (valid host (rows.mergeSort le)) = true ∧
      acyclic (rows.mergeSort le) = true
  then some (rows.mergeSort le) else none

def parse (host : Bool) (text : String) : Option (List Record) := do
  let version :: lines := (text.splitOn "\n").map tokens |>.filter (! ·.isEmpty) | none
  if version != ["phys_version", "1"] then none else
    (lines.mapM parseLine).bind (check host)

def write (rows : List Record) : String :=
  "phys_version 1\n" ++ String.join (rows.map fun r =>
    String.intercalate " " (keyword r.kind :: r.args) ++ "\n")

/-! ## Properties -/

theorem check_sound {host : Bool} {rows out : List Record}
    (h : check host rows = some out) :
    (out.map keyOf).Nodup ∧ (∀ r ∈ out, valid host out r = true) ∧ acyclic out = true ∧
    out.Perm rows := by
  unfold check at h
  split at h
  · rename_i hc
    obtain ⟨hn, hv, ha⟩ := hc
    cases h
    exact ⟨hn, List.all_eq_true.mp hv, ha, List.mergeSort_perm rows le⟩
  · cases h

/-- Every accepted document has unique keys, satisfies every cross-record rule
    against itself, has no mimic cycle, and is a permutation of its records. -/
theorem parse_sound {host : Bool} {text : String} {out : List Record}
    (h : parse host text = some out) :
    (out.map keyOf).Nodup ∧ (∀ r ∈ out, valid host out r = true) ∧ acyclic out = true := by
  unfold parse at h
  split at h
  · rename_i version lines _
    simp only [Option.bind] at h
    split at h
    · cases h
    · cases hm : lines.mapM parseLine with
      | none => simp [hm] at h
      | some rows =>
        simp only [hm] at h
        obtain ⟨n, v, a, _⟩ := check_sound h
        exact ⟨n, v, a⟩
  · cases h

theorem write_prefix (rows : List Record) :
    ∃ rest, write rows = "phys_version 1\n" ++ rest := ⟨_, rfl⟩

theorem normalize_ordered (a b : String) (rest : List String) :
    ∃ x y, normalize .pair (a :: b :: rest) = x :: y :: rest ∧ ¬ y < x := by
  unfold normalize
  by_cases h : b < a
  · refine ⟨b, a, by simp [h], ?_⟩
    exact String.lt_asymm h
  · exact ⟨a, b, by simp [h], h⟩

#guard (parse false "phys_version 1\nphys_mass missing 1 0 0 0 1 1 1 0 0 0\n").isNone
#guard (parse false "phys_version 2\n").isNone
#guard (parse false "phys_version 1\nphys_filter all\nphys_gravity 0 0 0\n").map write ==
  some "phys_version 1\nphys_gravity 0 0 0\nphys_filter all\n"
#guard (parse false "phys_version 1\nphys_pair b a allow\n").isNone
#guard (parse false ("phys_version 1\nphys_collider b - - sphere 0 0 0 1 0 0 0 1\n" ++
  "phys_collider a - - sphere 0 0 0 1 0 0 0 1\nphys_pair b a allow\n")).map write ==
  some ("phys_version 1\nphys_collider a - - sphere 0 0 0 1 0 0 0 1\n" ++
    "phys_collider b - - sphere 0 0 0 1 0 0 0 1\nphys_pair a b allow\n")
#guard (parse false "phys_version 1\nphys_body a wobbly 0 0 0 1 0 0 0\n").isNone
#guard (parse false "phys_version 1\nphys_gravity 0 0 1e\n").isNone
#guard (parse false "phys_version 1\nphys_gravity 1. .5 -2e+3\n").isSome
#guard (parse false "phys_version 1\nphys_collider c - - triangle ../x.obj o\n").isNone
#guard (parse false "phys_version 1\nphys_collider c - - triangle - o\n").isNone
#guard (parse true "phys_version 1\nphys_collider c - - triangle - o\n").isSome
#guard (parse false ("phys_version 1\nphys_body a static 0 0 0 1 0 0 0\n" ++
  "phys_joint j a - revolute 0 0 0 1 0 0 0 0 0 0 1 0 0 0\nphys_mimic j j 1 0\n")).isNone
#guard (parse false ("phys_version 1\nphys_body a static 0 0 0 1 0 0 0\n" ++
  "phys_joint j a - fixed 0 0 0 1 0 0 0 0 0 0 1 0 0 0\nphys_limit j 0 1 - -\n")).isNone
#guard (parse false ("phys_version 1\nphys_body a dynamic 0 0 0 1 0 0 0\n" ++
  "phys_mass a 1 0 0 0 1 1 1 0 0 0\nphys_collider p a - plane 0 0 0 1 0 0 0\n")).isNone

end TobjPhys

/-- `Model [--host] FILE...`: for each file prints `== accept` and the
    canonical document, or `== reject`. -/
def main (args : List String) : IO UInt32 := do
  let (host, paths) := match args with
    | "--host" :: rest => (true, rest)
    | rest => (false, rest)
  if paths.isEmpty then return 2
  for path in paths do
    match TobjPhys.parse host (← IO.FS.readFile path) with
    | none => IO.print "== reject\n"
    | some rows => IO.print ("== accept\n" ++ TobjPhys.write rows)
  return 0
