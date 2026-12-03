"""The two rational certificates, with quartic coefficients in ascending order."""

# Entry (j,i) is the coefficient of s**j * u**i, where u=e-1.
QUARTIC_ROWS = (
    (64, 272, 464, 404, 188, 44, 4),
    (62, 196, 237, 142, 48, 10, 1),
    (25, 66, 52, 20, 3),
    (8, 10, 3),
    (1,),
)


def coefficients(tamper=False):
    if tamper:
        # Change the constant from 64 to 65, leaving the sign check intact.
        return ((65,) + QUARTIC_ROWS[0][1:],) + QUARTIC_ROWS[1:]
    return QUARTIC_ROWS


def moment_certificate(e, d, k, tamper=False):
    t = 2 * e + d - 2
    s = d - e**2 - 2
    common_numerator = (d - 2) * (t + 1)
    if k == 2:
        return common_numerator * s / (t**2 * (t + 2 * e + 4))
    if k != 3:
        raise ValueError("Only k=2 and k=3 have certificates.")
    u = e - 1
    quartic = sum(
        value * u**i * s**j
        for j, row in enumerate(coefficients(tamper))
        for i, value in enumerate(row)
    )
    return (
        common_numerator * quartic
        / (t**3 * (t - 2) * (t + 4) * (t + 2 * e + 6))
    )
