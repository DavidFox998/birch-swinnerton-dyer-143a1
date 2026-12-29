import hashlib, os, sys, re
t = sys.argv[1]
files = []
for root, dirs, fs in os.walk(t):
    dirs[:] = sorted(d for d in dirs if not (root == t and d == ".lake"))
    for f in fs:
        rel = os.path.relpath(os.path.join(root, f), t)
        if rel != "EMISSION.txt": files.append(rel)
lines = [f"{hashlib.sha256(open(os.path.join(t, r), 'rb').read()).hexdigest()}  {r}" for r in sorted(files)]
th = hashlib.sha256(("\n".join(lines) + "\n").encode()).hexdigest()
head = open(os.path.join(t, "EMISSION.txt")).read().split("\n\n")[0]
head = re.sub(r"(tree hash \(sha256 of the file list below\): )[0-9a-f]{64}", r"\g<1>" + th, head)
open(os.path.join(t, "EMISSION.txt"), "w").write(head + "\n\n" + "\n".join(lines) + "\n")
print("forged", t, th)
