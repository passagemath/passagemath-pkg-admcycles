r"""
Polynomials for StableGraph decorations.
"""
from sage.misc.misc_c import prod
from sage.rings.all import Integer, Rational

from .moduli import socle_degree


class KappaPsiPolynomial(object):
    r"""
    Polynomial in kappa and psi-classes on a common stable graph.

    The data is stored as a list monomials of entries (kappa,psi) and a list
    coeff of their coefficients. Here (kappa,psi) is a monomial in kappa, psi
    classes, represented as

    - ``kappa``: list of length self.gamma.num_verts() of lists of the form [3,0,2]
      meaning that this vertex carries kappa_1**3*kappa_3**2

    - ``psi``: dictionary, associating nonnegative integers to some legs, where
      psi[l]=3 means that there is a psi**3 at this leg for a KappaPsiPolynomial p. The values
      can not be zero.

    If ``p`` is such a polynomial, ``p[i]`` is of the form ``(kappa,psi,coeff)``.

    EXAMPLES::

        sage: from admcycles.polynomials import KappaPsiPolynomial
        sage: p1 = KappaPsiPolynomial([([[0, 1], [0, 0, 2]], {1:2, 2:3}), ([[], [0, 1]], {})], [-3, 5])
        sage: p1
        -3*(kappa_2)_0*(kappa_3^2)_1*psi_1^2*psi_2^3 + 5*(kappa_2)_1
    """
    def __init__(self, monom, coeff):
        assert isinstance(monom, list)
        for m in monom:
            assert isinstance(m, (list, tuple)) and len(m) == 2
            assert isinstance(m[0], list), m[0]  # kappa part
            assert isinstance(m[1], dict), m[1]  # psi part
        assert len(monom) == len(coeff)
        assert all(coeff)
        self.monom = monom
        self.coeff = coeff

    @staticmethod
    def kappa(vertex, index, numvert, g=None, n=None):
        r"""
        Returns the polynomial (kappa_index)_vertex

        INPUT:

        vertex : integer
          the vertex on which the kappa class is supported
        index : integer
          the index of the kappa class
        numvert : integer
          the total number of vertices

        EXAMPLES::

          sage: from admcycles.polynomials import KappaPsiPolynomial
          sage: KappaPsiPolynomial.kappa(0, 2, 4)
          (kappa_2)_0
          sage: KappaPsiPolynomial.kappa(2, 1, 3)
          (kappa_1)_2
        """
        if index == 0:
            return (2 * g - 2 + n) * KappaPsiPolynomial.one(numvert)
        if index < 0:
            return KappaPsiPolynomial([], [])
        li = [[] for i in range(numvert)]
        li[vertex] = (index - 1) * [0] + [1]
        # NOTE: the Python integer 1 is likely to be in the wrong base ring
        # see https://gitlab.com/jo314schmitt/admcycles/-/issues/83
        return KappaPsiPolynomial([(li, {})], [1])

    @staticmethod
    def psi(leg, numvert):
        r"""
        Return the polynomial (psi)_leg - must give total number of vertices

        EXAMPLES::

          sage: from admcycles.polynomials import KappaPsiPolynomial
          sage: KappaPsiPolynomial.psi(1, 4)
          psi_1
        """
        li = [[] for i in range(numvert)]
        # NOTE: the Python integer 1 is likely to be in the wrong base ring
        # see https://gitlab.com/jo314schmitt/admcycles/-/issues/83
        return KappaPsiPolynomial([(li, {leg: 1})], [1])

    @staticmethod
    def one(numvert):
        r"""
        Return one as a kappa-psi polynomial

        INPUT:

        numvert : integer
          the number of vertices

        EXAMPLES::

          sage: from admcycles.polynomials import KappaPsiPolynomial
          sage: KappaPsiPolynomial.one(4)
          1
        """
        # NOTE: the Python integer 1 is likely to be in the wrong base ring
        # see https://gitlab.com/jo314schmitt/admcycles/-/issues/83
        return KappaPsiPolynomial([([[] for cnt in range(numvert)], {})], [1])

    def __eq__(self, other):
        # TODO: perform something more efficient
        if type(self) != type(other):
            raise TypeError
        return not (self - other)

    def __ne__(self, other):
        # TODO: perform something more efficient
        if type(self) != type(other):
            raise TypeError
        return bool(self - other)

    def __bool__(self):
        return bool(self.monom)

    # Python2 compatibility
    __nonzero__ = __bool__

    def copy(self):
        r"""
        TESTS::

            sage: from admcycles.polynomials import KappaPsiPolynomial
            sage: p = KappaPsiPolynomial([([[], [0, 1]], {0:3, 1:2})], [5])
            sage: q = p.copy()
            sage: q.monom[0][1][0] = 2
            sage: q.monom[0][0][1][1] = 2
            sage: q.coeff[0] = 3
            sage: p
            5*(kappa_2)_1*psi_0^3*psi_1^2
            sage: q
            3*(kappa_2^2)_1*psi_0^2*psi_1^2
        """
        res = KappaPsiPolynomial.__new__(KappaPsiPolynomial)
        res.monom = [([x[:] for x in k], p.copy()) for k, p in self.monom]
        res.coeff = self.coeff[:]
        return res

    def homogeneous_component(self, d):
        r"""
        Return the degree ``d`` components of this polynomial.

        EXAMPLES::

            sage: from admcycles.polynomials import KappaPsiPolynomial
            sage: p = KappaPsiPolynomial([([[], []], {}), ([[], [0, 1]], {0: 1}), ([[], []], {1: 1})], [1, 5, -2])
            sage: p.homogeneous_component(0)
            1
            sage: p.homogeneous_component(1)
            -2*psi_1
            sage: p.homogeneous_component(2)
            0
            sage: p.homogeneous_component(3)
            5*(kappa_2)_1*psi_0
        """
        res = KappaPsiPolynomial.__new__(KappaPsiPolynomial)
        res.monom = []
        res.coeff = []
        for i in range(len(self.monom)):
            if self.deg(i) == d:
                # make a copy of the i-th monomial
                k, p = self.monom[i]
                monomi = ([x[:] for x in k], p.copy())
                res.monom.append(monomi)
                res.coeff.append(self.coeff[i])
        return res

    def __iter__(self):  # TODO fix
        return iter([self[i] for i in range(len(self))])

    def __getitem__(self, i):
        return self.monom[i] + (self.coeff[i],)

    def __len__(self):
        return len(self.monom)

    def __neg__(self):
        return (-1) * self

    def __add__(self, other):  # TODO: Add __radd__
        r"""
        TESTS:

        Check that mutable data are not shared between the result and the terms::

            sage: from admcycles.polynomials import KappaPsiPolynomial
            sage: A = KappaPsiPolynomial.kappa(0, 2, 2)
            sage: B = KappaPsiPolynomial.psi(3, 2)
            sage: C = A + B
            sage: C.monom[1][1].update({2: 3})
            sage: A
            (kappa_2)_0
            sage: B
            psi_3
        """
        if not other:
            return self.copy()
        if not self:
            return other.copy()
        new = self.copy()
        for (k, p, c) in other:
            try:
                ind = new.monom.index((k, p))
                new.coeff[ind] += c
                if new.coeff[ind] == 0:
                    new.monom.pop(ind)
                    new.coeff.pop(ind)
            except ValueError:
                if not c:
                    raise RuntimeError('zero coefficient in a polynomial')
                new.monom.append(([x[:] for x in k], p.copy()))
                new.coeff.append(c)
        return new

    def __sub__(self, other):
        if not other:
            return self.copy()
        if not self:
            return -other.copy()
        new = self.copy()
        for (k, p, c) in other:
            try:
                ind = new.monom.index((k, p))
                new.coeff[ind] -= c
                if new.coeff[ind] == 0:
                    new.monom.pop(ind)
                    new.coeff.pop(ind)
            except ValueError:
                if not c:
                    raise RuntimeError('zero coefficient in a polynomial')
                new.monom.append(([x[:] for x in k], p.copy()))
                new.coeff.append(-c)
        return new

    def degree_list(self):
        return sorted(set(self.deg(i) for i in range(len(self))))

    # returns the degree of the ith term of self (default: i=0). If self is empty, give back None
    def deg(self, i=0):
        if not self.monom:
            return None
        else:
            (kappa, psi) = self.monom[i]
            return sum([sum((j + 1) * kvec[j] for j in range(len(kvec))) for kvec in kappa]) + sum(psi.values())

    # computes the pullback of self under a graph morphism described by dicv, dicl
    # returns a KappaPsiPolynomial on this graph
    def graphpullback(self, dicv, dicl):
        if len(self.monom) == 0:
            return KappaPsiPolynomial([], [])

        numvert_self = len(self.monom[0][0])
        numvert = len(dicv)

        preim = [[] for i in range(numvert_self)]
        for v in dicv:
            preim[dicv[v]].append(v)

        resultpoly = KappaPsiPolynomial([], [])
        for (kappa, psi, coeff) in self:
            # pullback of psi-classes
            psipolydict = {dicl[l]: psi[l] for l in psi}
            psipoly = KappaPsiPolynomial([([[] for i in range(numvert)], psipolydict)], [1])

            # pullback of kappa-classes
            kappapoly = prod([prod([sum([KappaPsiPolynomial.kappa(w, k + 1, numvert) for w in preim[v]])**kappa[v][k]
                             for k in range(len(kappa[v]))]) for v in range(numvert_self)])

            resultpoly += coeff * psipoly * kappapoly
        return resultpoly

    def rename_legs(self, dic):
        r"""
        Rename the legs according to ``dic``.
        """
        for count in range(len(self.monom)):
            self.monom[count] = (self.monom[count][0], {dic.get(
                l, l): self.monom[count][1][l] for l in self.monom[count][1]})
        return self

    # takes old kappa-data and embeds self in larger graph with numvert vertices on vertices start, start+1, ...
    def expand_vertices(self, start, numvert):
        for count in range(len(self.monom)):
            self.monom[count] = ([[] for i in range(start)] + self.monom[count][0] + [[]
                                 for i in range(numvert - start - len(self.monom[count][0]))], self.monom[count][1])
        return self

    def __radd__(self, other):
        if other == 0:
            return self.copy()

    def __mul__(self, other):
        if isinstance(other, KappaPsiPolynomial):
            return KappaPsiPolynomial([([kappaadd(kappa1[i], kappa2[i]) for i in range(len(kappa1))], {l: psi1.get(l, 0) + psi2.get(l, 0) for l in set(list(psi1) + list(psi2))}) for (kappa1, psi1) in self.monom for (kappa2, psi2) in other.monom], [a * b for a in self.coeff for b in other.coeff]).consolidate()
        # if isinstance(other,sage.rings.integer.Integer) or isinstance(other,sage.rings.rational.Rational):
        else:
            return self.__rmul__(other)

    def __rmul__(self, other):
        if isinstance(other, KappaPsiPolynomial):
            return self.__mul__(other)
        # if isinstance(other,sage.rings.integer.Integer) or isinstance(other,sage.rings.rational.Rational) or isinstance(other,int):
        else:
            new = self.copy()
            for i in range(len(self)):
                new.coeff[i] *= other
            return new

    def __pow__(self, exponent):
        if isinstance(exponent, (Integer, Rational, int)):
            return prod(exponent * [self])

    def _monomial_str(self, kappa, psi):
        r"""
        Return the string representation of the monomial ``kappa``, ``psi``.
        """
        result = []

        # kappa part
        for v, kappa_v in enumerate(kappa):
            kappa_str = []
            for deg, power in enumerate(kappa_v):
                if power:
                    deg += 1
                    kappa_str.append('kappa_%d^%d' % (deg, power) if power != 1 else 'kappa_%d' % deg)
            if kappa_str:
                result.append('({})_{}'.format('*'.join(kappa_str), v))

        # psi part
        for i, j in psi.items():
            result.append('psi_%d^%d' % (i, j) if j != 1 else 'psi_%d' % i)

        return '*'.join(result)

    def __repr__(self):
        r"""
        TESTS::

            sage: from admcycles.admcycles import KappaPsiPolynomial
            sage: x = polygen(ZZ)
            sage: m1 = ([[0,1,1]], {1: 2})
            sage: m2 = ([[1,0,1]], {})
            sage: m3 =([[]], {1:1})
            sage: m4 = ([], {1:1,2:1})
            sage: m5 = ([[]], {})
            sage: KappaPsiPolynomial([m1, m2, m3, m4, m5], [x-1, -1, x+2, -3, - x + 3])
            (x - 1)*(kappa_2*kappa_3)_0*psi_1^2 - (kappa_1*kappa_3)_0 + (x + 2)*psi_1 - 3*psi_1*psi_2 - x + 3

            sage: m1 = ([[]], {1:1})
            sage: m2 = ([[]], {})
            sage: KappaPsiPolynomial([m1, m2], [3, 4])
            3*psi_1 + 4
        """
        result = ''
        for i, (c, m) in enumerate(zip(self.coeff, self.monom)):
            cs = repr(c)
            ms = self._monomial_str(*m)
            has_add_or_sub = '+' in cs[1:] or '-' in cs[1:]
            if i:
                if cs[0] == '-':
                    if not has_add_or_sub:
                        result += ' - '
                        cs = repr(-c)
                    elif not ms:
                        result += ' - '
                        cs = cs[1:]
                    else:
                        result += ' + '
                else:
                    result += ' + '

            if not ms:
                result += '{}'.format(cs)
            elif has_add_or_sub:
                result += '({})*{}'.format(cs, ms)
            elif cs == '1':
                result += ms
            elif cs == '-1':
                result += '-{}'.format(ms)
            else:
                result += '{}*{}'.format(cs, ms)

        return result if result else '0'

    def dimension_filter(self, gamma, moduli):
        for i in range(len(self.monom) - 1, -1, -1):
            (kappa, psi) = self.monom[i]
            for v in range(gamma.num_verts()):
                # local check: we are not exceeding the socle degree at any of the vertices
                kappa_deg = sum([(k + 1) * kappa[v][k] for k in range(len(kappa[v]))])
                psi_deg = sum([psi[l] for l in gamma.legs(v, copy=False) if l in psi])
                socle = socle_degree(gamma.genera(v), gamma.num_legs(v), moduli)
                if kappa_deg + psi_deg > socle:
                    self.monom.pop(i)
                    self.coeff.pop(i)
                    break
        return self

    # TODO: this should rather be called "normalize"
    def consolidate(self, force=True):
        r"""
        Remove trailing zeroes in kappa and l with psi[l]=0 and things with coeff=0
        and sum up again.

        TESTS::

            sage: from admcycles.polynomials import KappaPsiPolynomial
            sage: KappaPsiPolynomial([([[], [0, 1]], {})], [5]).consolidate()
            5*(kappa_2)_1
            sage: KappaPsiPolynomial([([[0, 0], [0,1,0]], {})], [3]).consolidate()
            3*(kappa_2)_1
        """
        modified = force
        for i in range(len(self.monom)):
            kappa, psi = self.monom[i]
            for kap in kappa:
                if kap and kap[-1] == 0:
                    modified = True
                    while kap and not kap[-1]:
                        kap.pop()
            for l in list(psi):
                if not psi[l]:
                    modified = True
                    psi.pop(l)

        # now we check for possibly newly identified duplicates
        if modified:
            i = 0
            while i < len(self.monom):
                if not self.coeff[i]:
                    self.coeff.pop(i)
                    self.monom.pop(i)
                    continue
                m = self.monom[i]
                j = i + 1
                while True:
                    try:
                        j = self.monom.index(m, j)
                    except ValueError:
                        break
                    else:
                        self.coeff[i] += self.coeff[j]
                        self.monom.pop(j)
                        self.coeff.pop(j)
                if not self.coeff[i]:
                    self.monom.pop(i)
                    self.coeff.pop(i)
                else:
                    i += 1

        return self


def kappaadd(a, b):
    r"""
    Return sum of kappa-vectors for same vertex, so [0,2]+[1,2,3]=[1,4,3]
    """
    if len(a) < len(b):
        aprime = a + (len(b) - len(a)) * [0]
    else:
        aprime = a
    if len(b) < len(a):
        bprime = b + (len(a) - len(b)) * [0]
    else:
        bprime = b
    return [aprime[i] + bprime[i] for i in range(len(aprime))]
