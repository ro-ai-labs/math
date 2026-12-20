"""Run all analytic, algebraic and ray-field tests with one table computation."""
from flint import ctx

import integrality5
import inertia5
import normal5
import pure5
import resolvents5
from units5 import analytic


def main():
    with ctx.workprec(768):
        z = analytic()
        print("PASS normalized ratios at 3306 orbits", flush=True)
        resolvents5.verify(z)
        integrality5.verify(z)
        inertia5.main(z)
        pure = pure5.verify(z)
        normal5.verify(z, pure)
        print("PASS period five")


if __name__ == "__main__":
    main()
