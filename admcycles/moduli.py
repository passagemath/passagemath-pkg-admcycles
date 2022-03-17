r"""
The possible different moduli.

This module defines constants for the different moduli availabe in admcycles

- ``MODULI_SM`` : smooth curves
- ``MODULI_RT`` : rational tail (tree with genus 0 vertices but one)
- ``MODULI_CT`` : compact type (tree with any kind of vertices)
- ``MODULI_TL`` : tree like (tree with possibly self-loops)
- ``MODULI_ST`` : stable curves

EXAMPLES::

    sage: import admcycles.moduli as moduli
    sage: moduli.MODULI_CT
    2
"""

import numbers

# Moduli types
MODULI_SM = 0  # smooth curves
MODULI_RT = 1  # rational tails
MODULI_CT = 2  # compact type
MODULI_TL = 3  # tree like
MODULI_ST = 4  # stable curves

_moduli_to_str = {
    MODULI_SM: 'sm',
    MODULI_RT: 'rt',
    MODULI_CT: 'ct',
    MODULI_TL: 'tl',
    MODULI_ST: 'st'
}
_str_to_moduli = {v: k for k, v in _moduli_to_str.items()}


def get_moduli(arg, default=MODULI_ST, DRpy=False):
    if DRpy:
        return min(3, get_moduli(arg, default))
    if arg is None:
        return default
    elif isinstance(arg, str):
        try:
            return _str_to_moduli[arg]
        except KeyError:
            raise ValueError('invalid moduli {!r}'.format(arg))
    elif isinstance(arg, numbers.Integral):
        if arg < MODULI_SM or arg > MODULI_ST:
            raise ValueError('invalid moduli {!r}'.format(arg))
        return int(arg)
    else:
        raise TypeError("invalid moduli; must be a string 'sm', 'rt', 'ct', 'tl', or 'st' (got {!r})".format(arg))


def socle_degree(g, n, moduli):
    if moduli == MODULI_ST:
        # stable curves
        return 3 * g - 3 + n
    elif moduli == MODULI_TL:
        # tree-like
        # TODO: this is an over estimation. It is very likely that the socle dimension
        # is smaller.
        return 3 * g - 3 + n
    elif moduli == MODULI_CT:
        # compact type
        return 2 * g - 3 + n
    elif moduli == MODULI_RT:
        # rational tails
        return g - 2 + n - (g == 0)
    elif moduli == MODULI_SM:
        # smooth
        return g - 1 + (g == 0) - (n == 0)
    else:
        raise ValueError('unknown moduli')
