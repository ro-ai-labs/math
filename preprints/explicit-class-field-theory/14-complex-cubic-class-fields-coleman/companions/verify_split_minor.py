"""Verify the unique least-cost term of the minor in split_reductions.tex."""

# Use lexicographic points (a,b), steps (1,0),(0,1),(-1,-1), skipping
# ineligible rows. MATCHING[j] is the chosen zero-based row for column j.
MATCHING = [
    47, 1, 2, 3, 4, 53, 6, 56, 58, 7, 9, 5, 10, 62, 70, 12, 73, 14, 76, 16, 17, 79, 19,
    82, 84, 20, 22, 18, 23, 88, 11, 95, 98, 27, 101, 29, 50, 25, 32, 107, 34, 35, 36,
    31, 60, 33, 38, 116, 0, 122, 26, 40, 43, 44, 131, 46, 8, 42, 51, 137, 54, 55, 37,
    49, 86, 52, 61, 146, 150, 63, 13, 65, 15, 67, 68, 159, 162, 72, 21, 104, 77, 69, 80,
    170, 112, 75, 114, 78, 87, 81, 24, 177, 179, 90, 28, 92, 125, 89, 96, 188, 99, 100,
    134, 94, 105, 97, 108, 110, 142, 103, 144, 106, 115, 109, 39, 202, 41, 204, 206,
    119, 45, 153, 156, 118, 128, 127, 102, 130, 165, 124, 135, 168, 138, 140, 113, 133,
    143, 136, 145, 139, 64, 147, 66, 148, 230, 149, 71, 182, 74, 185, 236, 155, 237,
    158, 83, 194, 85, 239, 141, 161, 172, 164, 174, 167, 91, 175, 93, 243, 245, 178,
    209, 181, 212, 176, 160, 250, 191, 187, 111, 220, 169, 196, 198, 190, 200, 193, 120,
    226, 123, 228, 126, 205, 129, 232, 234, 203, 215, 214, 218, 208, 238, 211, 221, 222,
    224, 217, 151, 241, 154, 227, 157, 229, 247, 225, 163, 249, 166, 233, 219, 231, 171,
    252, 173, 235, 180, 254, 183, 240, 186, 242, 189, 260, 192, 246, 195, 244, 197, 251,
    199, 248, 207, 253, 210, 256, 213, 258, 216, 259, 261, 255, 262, 257, 223, 263
]
ONE = (1, 0, 0, 0, 0, 0)
DIRECTION = (-113, 302, 6, -351, -225, 475)


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def add(v, w):
    return tuple(x+y for x, y in zip(v, w))


def scale(a, v):
    return tuple(a*x for x in v)


def mul(v, j):
    """Multiply by the j-th root in basis 1,t,t²,u,tu,t²u.

    t³ = 1-t, u² = -tu-t²-1 and the third root is -t-u.
    """
    a, b, c, d, e, f = v
    x = (c, a-c, b, f, d-f, e)
    if j == 0:
        return x
    y = (-d-e, -f, -d, a-f, b-d+f, c-e)
    return y if j == 1 else scale(-1, add(x, y))


def cost(v, a, b):
    # v already includes the common denominator 141.
    for k, j in [(a, 0), (b, 1)]:
        for _ in range(abs(k)):
            v = add(v, mul(mul(v, j), j)) if k > 0 else mul(v, j)
    return sum(u*w for u, w in zip(DIRECTION, v))


def build():
    points = [(a, b) for a in range(-6, 7) for b in range(-6, 7) if abs(a-b) <= 6]
    ix = {s: i for i, s in enumerate(points)}
    rows = []
    for a, b in points:
        for j, (da, db) in enumerate([(1, 0), (0, 1), (-1, -1)]):
            def step(i):
                return a+i*da, b+i*db

            if step(3) not in ix:
                continue
            t = mul(ONE, j)
            u = mul(t, j)
            B = add(scale(-95, ONE), add(scale(-50, t), scale(-106, u)))
            D = add(scale(-31, ONE), add(scale(-46, t), scale(4, u)))
            row = {}
            for s, r in [(step(0), 0), (step(1), cost(B, a, b)), (step(3), cost(D, a, b))]:
                for k in ([j] if j < 2 else [0, 1]):
                    row[2*ix[s]+k] = r
            rows.append(row)
    check(len(rows) == 264 and len(set(MATCHING)) == len(MATCHING) == 254, "size")
    check(set(range(264))-set(MATCHING) == {30, 48, 57, 59, 117, 121, 132, 152, 184, 201},
          "omitted rows")
    return [rows[i] for i in MATCHING]


def main():
    rows = build()
    # Find column potentials, then verify every reduced cost directly.
    p = [0]*254
    for _ in range(254):
        for i, row in enumerate(rows):
            for j, c in row.items():
                p[j] = min(p[j], p[i]+c-row[i])
    tight = []
    for i, row in enumerate(rows):
        r = {j: c-row[i]+p[i]-p[j] for j, c in row.items()}
        check(min(r.values()) == r[i] == 0, "dual bound")
        tight.append({j for j in r if r[j] == 0})
    count = sum(map(len, tight))
    free = set(range(254))
    while free:
        forced = {i for i in free if tight[i] & free == {i}}
        check(forced, "unique perfect matching")
        free -= forced
    minimum = sum(row[i] for i, row in enumerate(rows))
    check(count == 513 and minimum == -2544014, "certificate data")
    print("PASS 254 forced assignments,", count, "tight edges, minimum cost", minimum)


if __name__ == "__main__":
    main()
