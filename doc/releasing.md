# Releasing

The repository publishes two things on two independent release trains. Each has
its own version source and tag namespace; do not mix them.

| | C++ library + PyPI | npm package (`web/`) |
| --- | --- | --- |
| Version source | `CMakeLists.txt` (`TINYOBJLOADER_VERSION`), `pyproject.toml` (`[project].version`) | `web/package.json` |
| Tag pattern | `v*`, e.g. `v2.0.0rc16` | `npm-v*`, e.g. `npm-v2.0.0-rc.14` |
| Workflows | `unit.yml`, `python.yml` | `npm-publish.yml` |
| Approval gate | a required reviewer approves the `release` environment | maintainer 2FA approval of the staged package |

Read the versions from the files rather than from any document:

```bash
grep TINYOBJLOADER_VERSION CMakeLists.txt
python3 -c 'import tomllib;print(tomllib.load(open("pyproject.toml","rb"))["project"]["version"])'
node -p "require('./web/package.json').version"
```

The npm train has its own `npm-` prefix because the repository's `v*` tags do
not track the npm version: an npm workflow on `v*` would fire on every C++/PyPI
release and fail its version check.

Never use `git push --tags`: it pushes every local tag and can start both trains.

## PyPI (`tinyobjloader`)

The version lives only in `pyproject.toml`; `setup.py` reads it from there.
Use the PEP 440 spelling (`2.0.0rc16`, not `2.0.0-rc.16`).

1. Bump `version` in `pyproject.toml`. It must never have been uploaded to
   PyPI, which refuses to reuse a version even after a deletion:

   ```bash
   curl -s https://pypi.org/pypi/tinyobjloader/json \
     | python3 -c 'import json,sys;print(sorted(json.load(sys.stdin)["releases"]))'
   ```

2. Check the package locally (see [ci.md](ci.md#reproducing-ci-locally)):
   `pytest` with and without numpy, `python -m build --sdist`,
   `twine check --strict dist/*`.

3. Merge to `release` and wait for `python.yml` to pass on that commit.

4. Tag exactly `v` + the `pyproject.toml` version, on that commit, and push only
   that tag:

   ```bash
   version=$(python3 -c 'import tomllib;print(tomllib.load(open("pyproject.toml","rb"))["project"]["version"])')
   git tag -a "v$version" -m "tinyobjloader $version"
   git push origin "v$version"
   ```

5. `python.yml` rebuilds and tests every wheel. `upload_all` then checks the tag
   against `pyproject.toml` and publishes wheels and sdist with PyPI Trusted
   Publishing (OIDC; no API token is stored anywhere). The job waits on the
   `release` environment until a required reviewer approves it: open the run,
   **Review deployments**, tick `release`, **Approve and deploy** (or
   **Reject**, which publishes nothing). Pending approvals expire after 30 days.

6. Verify in a fresh venv: `pip install tinyobjloader==<version>` (add `--pre`
   for a prerelease), then `python -c "import tinyobjloader as t; print(t.__version__)"`.
   For a final release also check that plain `pip install tinyobjloader` picks it.

Prerelease versions (`rc`, `b`, `a`) are only installed with `pip install --pre`
or an exact pin; plain `pip install tinyobjloader` resolves to the newest final
release. Before 2.0.0 that was the unrelated `0.1`.

### Tags that do not match `pyproject.toml`

`v*` tags are shared with the C++ library. A C++-only tag whose version differs
from `pyproject.toml` still runs `python.yml`; the wheels build, and
`upload_all` then fails the version check and publishes nothing. That red job
is expected; to avoid it, keep the PyPI version in step with C++ releases.

### One-time setup (required for the upload to work)

* PyPI project **tinyobjloader → Publishing → Trusted publishers** must list
  repository `tinyobjloader/tinyobjloader`, workflow `python.yml`, environment
  `release`.
* The GitHub environment `release` (**Settings → Environments**) has required
  reviewers and only lets `v*` tags deploy. Without it, a matching tag would
  publish as soon as CI passes.

## npm (`tinyobj`)

`npm-publish.yml` runs only on an `npm-v*` tag push. It stages the package with
npm Trusted Publishing; a maintainer then approves it with 2FA. The complete
procedure, including local publishing, dist-tags and troubleshooting, is in
[web/PUBLISHING.md](../web/PUBLISHING.md). In short:

1. Bump `version` in `web/package.json` (never previously published).
2. Check: `cd web && npm run test:native && ./build.sh && npm test && npm pack --dry-run`
   (expect exactly 7 files).
3. Commit and push the bump, then tag from the file and push only that tag:

   ```bash
   version=$(node -p "require('./web/package.json').version")
   git tag -a "npm-v$version" -m "tinyobj npm $version"
   git push origin "npm-v$version"
   ```

4. Approve: `npm stage list tinyobj`, then `npm stage approve <stage-id>` (2FA).

Dist-tags follow the version: a prerelease goes to `next`, a stable release to
`latest`. The first release, `2.0.0-rc.13`, was published by hand and promoted
to `latest` with `npm dist-tag add tinyobj@2.0.0-rc.13 latest`.

npm never allows reusing a version and cannot unpublish after 72 hours; use
`npm deprecate tinyobj@<version> "<reason>"` instead.
