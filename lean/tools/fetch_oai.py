"""Fetch only the pinned OpenAI modules used in this project and check SHA-256."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

REV = "0a7d702ba75db81ba09de7600adeefcd637588c1"
URL = "https://github.com/openai/math.git"
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent / ".lake" / "oai-src"
FILES = json.loads((HERE / "vojta-modules.json").read_text())


def fetch(files, repo):
    def git(*args, data=None):
        return subprocess.check_output(["git", "-C", str(repo), *args], input=data)

    git("init", "--quiet")
    git("remote", "add", "origin", URL)
    git("config", "remote.origin.promisor", "true")
    git("config", "remote.origin.partialclonefilter", "blob:none")
    git("fetch", "--quiet", "--no-tags", "--depth=1", "--filter=blob:none", "origin", REV)
    tree = git("ls-tree", "-r", REV, "lean/OAI")
    entries = {}
    for line in tree.decode().splitlines():
        meta, path = line.split("\t", 1)
        if path[5:] in files:
            entries[path[5:]] = meta.split()[2]
    for offset in range(0, len(files), 200):
        batch = files[offset:offset+200]
        query = "".join(entries[f] + "\n" for f in batch).encode()
        git("-c", "fetch.negotiationAlgorithm=noop", "fetch", "--quiet", "--no-tags",
            "--no-write-fetch-head", "--no-auto-maintenance", "--refetch",
            "--filter=blob:none", "origin", "--stdin", data=query)
        raw = git("cat-file", "--batch", data=query)
        pos = 0
        for path in batch:
            end = raw.index(b"\n", pos)
            obj, kind, size = raw[pos:end].decode().split()
            if obj != entries[path] or kind != "blob":
                raise ValueError(f"Invalid Git response for {path}")
            body = raw[end+1:end+1+int(size)]
            pos = end + 2 + int(size)
            if sha256(body).hexdigest() != FILES[path]:
                raise ValueError(f"Unexpected SHA-256 for {path}")
            dest = ROOT / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(body)


def main():
    pending = []
    for path, digest in FILES.items():
        dest = ROOT / path
        if not path.startswith("OAI/") or ".." in Path(path).parts:
            raise ValueError(f"Invalid module path {path}")
        if not dest.is_file() or sha256(dest.read_bytes()).hexdigest() != digest:
            pending.append(path)
    if pending:
        ROOT.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=ROOT.parent) as tmp:
            fetch(pending, Path(tmp))
    print(f"Verified {len(FILES)} OpenAI modules at {REV}.")


if __name__ == "__main__":
    main()
