"""C356: the lifts of the DropRatioMin words. For each root Order m and k >= 1: the word
1^k word(m) 0^z at Order m + k (z fills to L(m + k)); is it a drop word (staircase under the
wall), is 3^k | e(m) (e = 2^L - c - 1), and is it the minimum word of Order m + k."""
import sys

def L(n):
    return (3**n).bit_length()  # 1 + logint(3^n, 2)

def is_drop_word(w, n):
    """w a 0/1 string: n ones, length L(n), the staircase of its ones under the wall."""
    if len(w) != L(n) or w.count("1") != n or w[0] != "1":
        return False
    ks = [i for i, ch in enumerate(w) if ch == "1"]
    return all(3**j >= 2**k for j, k in enumerate(ks))

def class_id(w, n):
    ln = len(w)
    rho = 0
    o = 0
    for i, ch in enumerate(w):
        if ch == "1":
            rho += 3**(n - 1 - o) * 2**i
            o += 1
    c = (-rho * pow(3**n, -1, 2**ln)) % 2**ln
    return c or 2**ln

def v3(x):
    v = 0
    while x % 3 == 0:
        x //= 3
        v += 1
    return v

mins = {}
for line in open(sys.argv[1]):
    f = line.split()
    mins[int(f[0])] = (f[3], int(f[5]))
top = max(mins)
rows = []
for m in range(1, top):
    w, c = mins[m]
    e = 2**L(m) - c - 1
    for k in range(1, 7):
        n = m + k
        if n > top:
            break
        z = L(n) - L(m) - k
        if z < 0:
            continue
        lw = "1" * k + w + "0" * z
        adm = is_drop_word(lw, n)
        div = v3(e) >= k
        ismin = lw == mins[n][0]
        rows.append((m, k, adm, div, ismin))
        if ismin and not (adm and div):
            print("min without:", m, k, adm, div)
both = [r for r in rows if r[2] and r[3]]
print("pairs (m, k):", len(rows), " admissible and 3^k | e:", len(both),
      " of them the minimum:", sum(r[4] for r in both))
print("admissible, 3^k | e, not the minimum:", [(r[0], r[1]) for r in both if not r[4]])
print("minimum:", [(r[0], r[1]) for r in rows if r[4]])
print("3^k | e but not admissible:", [(r[0], r[1]) for r in rows if r[3] and not r[2]][:40])

def drop_value(w, n):
    c = class_id(w, n)
    x = c
    for ch in w:
        x = (3 * x + 1) // 2 if x % 2 else x // 2
    return c, x

bad = 0
for (m, k, adm, div, ismin) in rows:
    if not (adm and div) or m < 13:
        continue
    n = m + k
    z = L(n) - L(m) - k
    w, c = mins[m]
    cm, vm = drop_value(w, m)
    lw = "1" * k + w + "0" * z
    cl, vl = drop_value(lw, n)
    e = 2**L(m) - cm - 1
    if (vl, cl) != (3**n - (3**m - vm) // 2**z, 2**L(n) - 1 - 2**k * e // 3**k):
        bad += 1
print("lift formulas checked on", sum(1 for r in rows if r[2] and r[3] and r[0] >= 13), "pairs, failures:", bad)

for (m, k, adm, div, ismin) in rows:
    if not (adm and div) or m < 13:
        continue
    n = m + k
    z = L(n) - L(m) - k
    w, c = mins[m]
    cm, vm = drop_value(w, m)
    lw = "1" * k + w + "0" * z
    cl, vl = drop_value(lw, n)
    e = 2**L(m) - cm - 1
    okc = cl == 2**L(n) - 1 - 2**k * e // 3**k
    okv = vl == 3**n - (3**m - vm) // 2**z
    print(m, k, "min" if ismin else "-", "c ok" if okc else "c no", "v ok" if okv else "v no", "z", z)

agree = 0
tot = 0
for (m, k, adm, div, ismin) in rows:
    if not adm:
        continue
    n = m + k
    z = L(n) - L(m) - k
    w, c = mins[m]
    cm, vm = drop_value(w, m)
    lw = "1" * k + w + "0" * z
    cl, vl = drop_value(lw, n)
    e = 2**L(m) - cm - 1
    room = (e * 2**k) % 3**k == 0 and (3**m - vm) % 2**z == 0
    fam = room and cl == 2**L(n) - 1 - 2**k * e // 3**k
    tot += 1
    agree += (room == fam)
print("admissible lifts:", tot, " both rooms <=> family form:", agree)
