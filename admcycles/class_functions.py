from sage.structure.parent import Parent
from sage.structure.element import Element
from sage.structure.unique_representation import UniqueRepresentation
from sage.categories.commutative_algebras import CommutativeAlgebras
from sage.rings.rational_field import QQ
from sage.rings.integer_ring import ZZ
from sage.groups.class_function import ClassFunction
from sage.structure.richcmp import op_EQ, op_NE


class FGClassFunctions(UniqueRepresentation, Parent):
    """
    Ring of class functions on a finite group G.

    This parent represents the ring of class functions on a finite group G.
    This allows class functions to be used with the Sage parent-element framework,
    enabling their use in polynomial rings and other algebraic structures.

    EXAMPLES::

        sage: from admcycles.class_functions import FGClassFunctions
        sage: G = SymmetricGroup(3)
        sage: R = FGClassFunctions(G)
        sage: R
        Class Functions on Symmetric group of order 3! as a permutation group

        sage: # Creating and using elements
        sage: chars = R.irreducible_characters()
        sage: chi = chars[1]  # standard character
        sage: chi
        Class function with values [2, 0, -1]

        sage: # Using in a polynomial ring
        sage: P = PolynomialRing(R, 'x, y')
        sage: x, y = P.gens()
        sage: f = x + R.one() * y
        sage: f
        x + y
    """

    def __init__(self, G, category=None):
        """
        Initialize the ring of class functions on G.

        INPUT:
        - G -- a finite group

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: R.group() is G
            True
            sage: R.base_ring()
            Rational Field
        """
        self._group = G
        if category is None:
            category = CommutativeAlgebras(QQ)
        Parent.__init__(self, base=QQ, category=category)

    def _repr_(self):
        """
        Return a string representation.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: FGClassFunctions(G)
            Class Functions on Symmetric group of order 3! as a permutation group
        """
        return f"Class Functions on {self._group}"

    def group(self):
        """
        Return the group associated with this ring of class functions.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: R.group() is G
            True
        """
        return self._group

    def base_ring(self):
        """
        Return the base ring of this ring of class functions.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: R.base_ring()
            Rational Field
        """
        return QQ

    def is_prime_field(self):
        """
        Check if the ring is a prime field.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: R.is_prime_field()
            False
        """
        return False

    def _element_constructor_(self, x):
        """
        Convert x into an element of this ring of class functions.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)

            sage: # From a class function
            sage: chars = R.irreducible_characters()
            sage: R(chars[0])
            Class function with values [1, -1, 1]

            sage: # From a scalar
            sage: R(3)
            Class function with values [3, 3, 3]
        """
        if isinstance(x, FGClassFunction) and x.parent() is self:
            return x

        # Try to convert from a ClassFunction object
        if hasattr(x, '_gap_classfunction') or hasattr(x, '_gap_classfunction'):
            # Convert an existing class function
            if hasattr(x, '_group') and x._group == self._group:
                return self.element_class(self, x.values())
            else:
                raise ValueError(
                    f"Cannot convert class function on {getattr(x, '_group', 'unknown group')} to class function on {self._group}")

        # Try to convert from a list of values
        if isinstance(x, (list, tuple)):
            return self.element_class(self, list(x))

        # Try to convert from a scalar
        if x in QQ or x in ZZ:
            values = [x] * len(self._group.conjugacy_classes())
            return self.element_class(self, values)

        raise TypeError(f"Cannot convert {x} to a class function")

    def _coerce_map_from_(self, S):
        """
        Return True if coercion from S is possible.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: R.has_coerce_map_from(ZZ)
            True
            sage: R.has_coerce_map_from(QQ)
            True
        """
        # We can coerce from the rationals, integers, etc.
        if S is ZZ or S is QQ:
            return True

        # We can coerce from another FGClassFunctions if the groups are the same
        if isinstance(S, FGClassFunctions) and S.group() == self.group():
            return True

        return False

    def zero(self):
        """
        Return the zero class function.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: R.zero()
            Class function with values [0, 0, 0]
            sage: R.zero() + R.zero() == R.zero()
            True
        """
        values = [0] * len(self._group.conjugacy_classes())
        return self.element_class(self, values)

    def one(self):
        """
        Return the trivial character (the identity element).

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: R.one()
            Class function with values [1, 1, 1]
            sage: R.one() * R.one() == R.one()
            True
        """
        values = [1] * len(self._group.conjugacy_classes())
        return self.element_class(self, values)

    def irreducible_characters(self):
        """
        Return the irreducible characters of the group.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: chars = R.irreducible_characters()
            sage: len(chars)
            3
            sage: # Order matters, but these characters should match standard S3 characters
            sage: # For S3, we should have: identity, transpositions, 3-cycles
            sage: G.conjugacy_classes() # doctest: +NORMALIZE_WHITESPACE
            [Conjugacy class of cycle type [1, 1, 1] in Symmetric group of order 3! as a permutation group,
             Conjugacy class of cycle type [2, 1] in Symmetric group of order 3! as a permutation group,
             Conjugacy class of cycle type [3] in Symmetric group of order 3! as a permutation group]
            sage: chars # doctest: +NORMALIZE_WHITESPACE
            [Class function with values [1, -1, 1],
             Class function with values [2, 0, -1],
             Class function with values [1, 1, 1]]
            sage: # These are: sign character, standard character, trivial character
        """
        # Get the original irreducible characters
        chars = self._group.irreducible_characters()
        # Convert them to our format
        return [self.element_class(self, char.values()) for char in chars]

    def regular_character(self):
        """
        Return the regular character of the group.

        The regular character of a group G is a class function where:
        - The value on the identity element is |G| (the order of the group)
        - The value on all other conjugacy classes is 0

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: chi = R.regular_character()
            sage: chi.values()
            [6, 0, 0]

            sage: # Verify it's the sum of dim(chi_i) * chi_i for all irr chars
            sage: chars = R.irreducible_characters()
            sage: sum(chi.degree() * chi for chi in chars) == chi
            True
        """
        n = self._group.order()
        values = [0] * len(self._group.conjugacy_classes())
        values[0] = n  # Identity is always the first conjugacy class
        return self.element_class(self, values)

    def trivial_character(self):
        """
        Return the trivial character of the group.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: trivial = R.trivial_character()
            sage: trivial.values()
            [1, 1, 1]
            sage: trivial == R.one()
            True
        """
        # Find the trivial character that has all values = 1
        for chi in self.irreducible_characters():
            if all(v == 1 for v in chi.values()):
                return chi
        # Fallback to the one() method
        return self.one()

    def sign_character(self):
        """
        Return the sign character of the group, if it exists.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: sign = R.sign_character()
            sage: sign.values()
            [1, -1, 1]
        """
        # For symmetric groups, the sign character has specific values
        if "Symmetric group" in str(self._group):
            for chi in self.irreducible_characters():
                # For S3, sign character has values [1, -1, 1]
                # For general Sn, sign character has values 1,-1,1,-1,... based on parity
                if chi.values()[1] == -1:  # Check value on transposition
                    return chi
        # Fallback - look for determinant character
        for chi in self.irreducible_characters():
            if chi.is_irreducible() and chi.degree() == 1 and chi != self.trivial_character():
                return chi
        # If no sign character, return trivial character
        return self.trivial_character()

    def standard_character(self):
        """
        Return the standard character of the group, if it exists.

        For symmetric groups S_n, the standard character is the character of the 
        (n-1)-dimensional standard representation, obtained from the natural 
        permutation representation by removing the trivial subrepresentation.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: std = R.standard_character()
            sage: std.values()
            [2, 0, -1]
            sage: std.degree()
            2
            
            sage: G4 = SymmetricGroup(4)
            sage: R4 = FGClassFunctions(G4)
            sage: std4 = R4.standard_character()
            sage: std4.degree()
            3
        """
        # For symmetric groups, the standard character has degree n-1
        if "Symmetric group" in str(self._group):
            n = self._group.degree()  # Get the degree of S_n
            # Look for irreducible character with degree n-1
            for chi in self.irreducible_characters():
                if chi.degree() == n - 1:
                    return chi
        
        # Fallback - return first character with degree > 1
        for chi in self.irreducible_characters():
            if chi.degree() > 1:
                return chi
        # If not found, return trivial character
        return self.trivial_character()

    def basis(self):
        """
        Return a basis for the space of class functions.

        The irreducible characters form a basis for the space of class functions.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: basis = R.basis()
            sage: len(basis)
            3
            sage: # Find the trivial character in the basis
            sage: [b for b in basis if all(v == 1 for v in b.values())][0]
            Class function with values [1, 1, 1]
        """
        return self.irreducible_characters()

    def dimension(self):
        """
        Return the dimension of the space of class functions.

        The dimension equals the number of conjugacy classes.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: R.dimension()
            3
            sage: len(R.basis())
            3
        """
        return len(self._group.conjugacy_classes())

    def from_schur_function(self, F):
        """
        Convert a Schur function to a class function on the symmetric group.

        Given a symmetric function F in the Schur basis, interpret it as a
        virtual character of the symmetric group S_n, where n is determined
        by the size of the partitions appearing in F.

        This uses the fundamental correspondence between Schur functions s_λ
        and irreducible characters of symmetric groups S_n.

        INPUT:

        - ``F`` -- an element of SymmetricFunctions(R).schur() for some ring R

        OUTPUT:

        A class function on the symmetric group corresponding to F.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: s = SymmetricFunctions(ZZ).schur()
            
            sage: # Test with S3
            sage: G3 = SymmetricGroup(3)
            sage: R3 = FGClassFunctions(G3)
            
            sage: # Convert s[2,1] (standard character of S3)
            sage: f1 = s([2,1])
            sage: chi1 = R3.from_schur_function(f1)
            sage: chi1.values()
            [2, 0, -1]
            sage: chi1 == R3.standard_character()
            True
            
            sage: # Convert s[3] (trivial character of S3)
            sage: f2 = s([3])
            sage: chi2 = R3.from_schur_function(f2)
            sage: chi2.values()
            [1, 1, 1]
            sage: chi2 == R3.trivial_character()
            True
            
            sage: # Convert s[1,1,1] (sign character of S3)
            sage: f3 = s([1,1,1])
            sage: chi3 = R3.from_schur_function(f3)
            sage: chi3.values()
            [1, -1, 1]
            sage: chi3 == R3.sign_character()
            True
            
            sage: # Test linear combination: s[2,1] + 2*s[3]
            sage: f4 = s([2,1]) + 2*s([3])
            sage: chi4 = R3.from_schur_function(f4)
            sage: chi4.values()
            [4, 2, 1]
            sage: chi4 == chi1 + 2*chi2
            True

        TESTS::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: s = SymmetricFunctions(QQ).schur()
            
            sage: # Test with S4
            sage: G4 = SymmetricGroup(4)
            sage: R4 = FGClassFunctions(G4)
            
            sage: # Standard representation
            sage: f = s([3,1])
            sage: chi = R4.from_schur_function(f)
            sage: chi.degree()
            3
            
            sage: # Zero function
            sage: zero_f = s.zero()
            sage: zero_chi = R4.from_schur_function(zero_f)
            sage: zero_chi == R4.zero()
            True
        """
        from sage.combinat.symmetric_group_representations import SymmetricGroupRepresentation
        
        # Get the monomial coefficients (partition -> coefficient mapping)
        coeffs = F.monomial_coefficients()
        
        if not coeffs:
            # Empty/zero function
            return self.zero()
        
        # Determine the degree n from the partitions
        partitions = list(coeffs.keys())
        if not partitions:
            return self.zero()
            
        # All partitions should have the same size for a homogeneous symmetric function
        sizes = [sum(partition) for partition in partitions]
        if len(set(sizes)) > 1:
            raise ValueError(f"Partitions have different sizes: {sizes}. "
                           "The symmetric function must be homogeneous.")
        
        n = sizes[0] if sizes else 0
        
        # Verify that the group is S_n
        if not (hasattr(self._group, 'degree') and self._group.degree() == n):
            raise ValueError(f"The symmetric function has degree {n}, but the group is not S_{n}. "
                           f"Group: {self._group}")
        
        # Build the class function as a linear combination
        result = self.zero()
        
        for partition, coeff in coeffs.items():
            # Create the symmetric group representation for this partition
            rho = SymmetricGroupRepresentation(partition)
            
            # Convert to character (this gives a Sage ClassFunction)
            sage_char = rho.to_character()
            
            # Convert to our FGClassFunction format
            fg_char = self.element_class(self, sage_char.values())
            
            # Add to the result with the appropriate coefficient
            result = result + coeff * fg_char
        
        return result

    Element = None  # Will be set to FGClassFunction


class FGClassFunction(Element):
    """
    A class function on a finite group G.

    This class represents a class function on a finite group G, wrapped to
    work within the Sage parent-element framework.

    EXAMPLES::

        sage: from admcycles.class_functions import FGClassFunctions
        sage: G = SymmetricGroup(3)
        sage: R = FGClassFunctions(G)
        sage: chars = R.irreducible_characters()
        sage: chi = R.sign_character()
        sage: chi
        Class function with values [1, -1, 1]

        sage: # Basic operations
        sage: -chi
        Class function with values [-1, 1, -1]
        sage: chi + chi
        Class function with values [2, -2, 2]
        sage: chi * chi
        Class function with values [1, 1, 1]
    """

    def __init__(self, parent, values):
        """
        Initialize a class function.

        INPUT:
        - parent -- the parent FGClassFunctions
        - values -- list of values on conjugacy classes

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: chars = R.irreducible_characters()
            sage: chi = chars[0]
            sage: chi.parent() is R
            True
            sage: len(chi.values())
            3
        """
        self._parent = parent
        self._group = parent.group()
        self._cf = ClassFunction(self._group, values)
        Element.__init__(self, parent)

    def _repr_(self):
        """
        String representation.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: chars = R.irreducible_characters()
            sage: chars[0]
            Class function with values [1, -1, 1]
        """
        return f"Class function with values {self.values()}"

    def values(self):
        """
        Return the list of values of the class function on the conjugacy classes.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: chars = R.irreducible_characters()
            sage: chi = chars[0]
            sage: chi.values()  # Can vary, e.g. [1, -1, 1]
            [1, -1, 1]
        """
        return self._cf.values()

    def _richcmp_(self, other, op):
        """
        Rich comparison implementation for class functions.

        This handles equality (==) and inequality (!=) tests.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: chars = R.irreducible_characters()
            sage: chi1 = chars[0]
            sage: chi2 = R(chi1.values())
            sage: chi3 = chars[1]

            sage: chi1 == chi2
            True
            sage: chi1 == chi3
            False
            sage: chi1 != chi3
            True
        """
        if op != op_EQ and op != op_NE:
            return NotImplemented

        equal = self.values() == other.values()
        return equal if op == op_EQ else not equal

    def __bool__(self):
        """
        Return True if self is nonzero.

        A class function is considered zero if all its values are zero.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: bool(R.zero())
            False
            sage: bool(R.one())
            True
            sage: chars = R.irreducible_characters()
            sage: all(bool(chi) for chi in chars)
            True
        """
        return any(v != 0 for v in self.values())

    def __neg__(self):
        """
        Return the negative of this class function.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: chars = R.irreducible_characters()
            sage: chi = R.sign_character()
            sage: -chi
            Class function with values [-1, 1, -1]
            sage: chi + (-chi) == R.zero()
            True
        """
        result = -self._cf  # Use the existing ClassFunction negation method
        return self.__class__(self.parent(), result.values())

    def _add_(self, other):
        """
        Add two class functions.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: chars = R.irreducible_characters()
            sage: chi1 = R.sign_character()
            sage: chi2 = R.standard_character()
            sage: chi1 + chi2
            Class function with values [3, -1, 0]
        """
        result = self._cf + other._cf
        return self.__class__(self.parent(), result.values())

    def _sub_(self, other):
        """
        Subtract two class functions.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: chars = R.irreducible_characters()
            sage: chi1 = R.sign_character()
            sage: chi2 = R.standard_character()
            sage: chi1 - chi2
            Class function with values [-1, -1, 2]
        """
        result = self._cf - other._cf
        return self.__class__(self.parent(), result.values())

    def _mul_(self, other):
        """
        Multiply two class functions.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: chars = R.irreducible_characters()
            sage: chi1 = R.sign_character()
            sage: chi2 = R.standard_character()
            sage: chi1 * chi2
            Class function with values [2, 0, -1]
        """
        result = self._cf * other._cf
        return self.__class__(self.parent(), result.values())

    def _lmul_(self, scalar):
        """
        Left multiplication by a scalar.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: chars = R.irreducible_characters()
            sage: chi = R.sign_character()
            sage: 3 * chi
            Class function with values [3, -3, 3]
        """
        if scalar in QQ:
            values = [scalar * v for v in self.values()]
            return self.__class__(self.parent(), values)
        return NotImplemented

    def _rmul_(self, scalar):
        """
        Right multiplication by a scalar.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: chars = R.irreducible_characters()
            sage: chi = R.sign_character()
            sage: chi * 3
            Class function with values [3, -3, 3]
        """
        return self._lmul_(scalar)

    def __call__(self, g):
        """
        Evaluate the class function on a group element g.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: chi = R.sign_character()  # sign character
            sage: chi(G.identity())
            1
            sage: chi(G((1,2,3)))
            1
            sage: chi(G((1,2)))
            -1
        """
        return self._cf(g)

    def scalar_product(self, other):
        """
        Return the scalar product of self with other.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: chars = R.irreducible_characters()
            sage: chars[0].scalar_product(chars[0])
            1
            sage: chars[0].scalar_product(chars[1])
            0
        """
        return self._cf.scalar_product(other._cf)

    def is_irreducible(self):
        """
        Return True if this class function is irreducible.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: chars = R.irreducible_characters()
            sage: all(chi.is_irreducible() for chi in chars)
            True
            sage: (chars[0] + chars[1]).is_irreducible()
            False
        """
        return self._cf.is_irreducible()

    def degree(self):
        """
        Return the degree of this class function.

        The degree is the value at the identity element.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: chars = R.irreducible_characters()
            sage: sorted([chi.degree() for chi in chars])
            [1, 1, 2]
        """
        return self._cf.degree()

    def irreducible_constituents(self):
        """
        Return a list of the irreducible characters appearing in this class function.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: chars = R.irreducible_characters()
            sage: chi = chars[0] + chars[1] + chars[2]
            sage: constituents = chi.irreducible_constituents()
            sage: len(constituents)
            3
            sage: # Check if original characters are in constituents
            sage: all(any(c.values() == chi.values() for c in constituents) for chi in chars)
            True
        """
        constituents = self._cf.irreducible_constituents()
        return tuple(self.__class__(self.parent(), c.values()) for c in constituents)

    def decompose(self):
        """
        Return a list of pairs (multiplicity, irreducible character) giving the decomposition.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: chars = R.irreducible_characters()
            sage: chi = chars[0] + 2*chars[1] + 3*chars[2]
            sage: decomp = chi.decompose()
            sage: len(decomp)
            3
            sage: sorted([m for m, c in decomp])
            [1, 2, 3]
        """
        decomp = self._cf.decompose()
        return tuple((m, self.__class__(self.parent(), c.values())) for m, c in decomp)

    def restrict(self, H):
        """
        Return the restriction of this class function to the subgroup H.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: H = G.subgroup([G((1,2))])
            sage: R = FGClassFunctions(G)
            sage: chi = R.standard_character()  # 2-dimensional character
            sage: chi_H = chi.restrict(H)
            sage: # Check dimensions of conjugacy classes
            sage: len(G.conjugacy_classes())
            3
            sage: len(H.conjugacy_classes())
            2
            sage: chi_H.values()  # Can vary
            [2, 0]
        """
        result = self._cf.restrict(H)
        # Create a new parent for the restricted class function
        parent = FGClassFunctions(H)
        return parent.element_class(parent, result.values())

    def induct(self, G):
        """
        Return the induced class function to the supergroup G.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: H = G.subgroup([G((1,2))])
            sage: RH = FGClassFunctions(H)
            sage: chi = RH.irreducible_characters()[1]  # non-trivial character of C2
            sage: chi_G = chi.induct(G)
            sage: # Check if induced character has right dimension
            sage: len(chi_G.values())
            3
            sage: chi_G.degree()  # Should equal [G:H] * chi.degree()
            3
        """
        result = self._cf.induct(G)
        # Create a new parent for the induced class function
        parent = FGClassFunctions(G)
        return parent.element_class(parent, result.values())

    def tensor_induct(self, G):
        """
        Return the tensor-induced class function to the supergroup G.

        This implements tensor induction as defined by Gluck and Isaacs, which
        generalizes ordinary induction by replacing direct sums with tensor products.
        
        The tensor-induced character χ^{⊗↑G} is defined by:
        χ^{⊗↑G}(g) = ∏_{t ∈ T_0} χ(t g^{n(t)} t^{-1})
        
        where T is a right transversal of H in G, T_0 contains one representative
        from each g-orbit on T, and n(t) is the size of the g-orbit of t.

        INPUT:

        - ``G`` -- a finite group containing self._group as a subgroup

        OUTPUT:

        The tensor-induced class function on G.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: H = G.subgroup([G((1,2))])
            sage: RH = FGClassFunctions(H)
            
            sage: # Tensor induction of trivial character
            sage: chi_trivial = RH.trivial_character()
            sage: chi_trivial_up = chi_trivial.tensor_induct(G)
            sage: chi_trivial_up.values()
            [1, 1, 1]
            sage: chi_trivial_up == FGClassFunctions(G).trivial_character()
            True
            
            sage: # Tensor induction of sign character of C2
            sage: # Find the sign character (the one that sends (1,2) to -1)
            sage: chi_sign = None
            sage: for chi in RH.irreducible_characters():
            ....:     if chi(G((1,2))) == -1:
            ....:         chi_sign = chi
            ....:         break
            sage: chi_sign.values()
            [1, -1]
            sage: chi_sign_up = chi_sign.tensor_induct(G)
            sage: chi_sign_up.values()
            [1, -1, 1]
            sage: chi_sign_up == FGClassFunctions(G).sign_character()
            True

        TESTS::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(4)
            sage: H = G.subgroup([G((1,2)), G((3,4))])  # Klein four-group
            sage: RH = FGClassFunctions(H)
            
            sage: # Check dimension formula: dim(χ^{⊗↑G}) = χ(1)^{[G:H]}
            sage: chi = RH.irreducible_characters()[1]  # Any non-trivial character
            sage: chi_up = chi.tensor_induct(G)
            sage: chi_up.degree()
            1
            sage: chi.degree() ** (G.order() // H.order())
            1
            
            sage: # Tensor induction preserves the trivial character
            sage: trivial = RH.trivial_character()
            sage: trivial_up = trivial.tensor_induct(G)
            sage: trivial_up == FGClassFunctions(G).trivial_character()
            True
            
            sage: # Test with cyclic subgroup C4 < S4
            sage: H_cyclic = G.subgroup([G((1,2,3,4))])  # Cyclic group of order 4
            sage: RH_cyclic = FGClassFunctions(H_cyclic)
            sage: chi_cyclic = RH_cyclic.trivial_character()
            sage: chi_cyclic_up = chi_cyclic.tensor_induct(G)
            sage: chi_cyclic_up == FGClassFunctions(G).trivial_character()
            True
            
            sage: # Test with dihedral group D4 < S4
            sage: D4 = G.subgroup([G((1,2,3,4)), G((1,3))])
            sage: RD4 = FGClassFunctions(D4)
            sage: chars_D4 = RD4.irreducible_characters()
            sage: chi_D4 = chars_D4[0]  # Trivial character
            sage: chi_D4_up = chi_D4.tensor_induct(G)
            sage: chi_D4_up.degree()
            1
            sage: chi_D4.degree() ** (G.order() // D4.order())
            1
        """
        H = self._group
        
        # Verify that H is a subgroup of G
        if not H.is_subgroup(G):
            raise ValueError(f"{H} is not a subgroup of {G}")
        
        # Get coset representatives
        # G.cosets(H) returns left cosets gH
        # For right cosets Hg, we use the same representatives g
        left_cosets = G.cosets(H)
        right_reps = [coset[0] for coset in left_cosets]  # Representatives for right cosets Hg
        
        # Create index dictionary for fast lookup
        index = {t: i for i, t in enumerate(right_reps)}
        
        # Compute character values for each conjugacy class representative of G
        G_conjugacy_classes = G.conjugacy_classes()
        G_representatives = [cc.representative() for cc in G_conjugacy_classes]
        
        tensor_induced_values = []
        
        for g in G_representatives:
            # For this g, find the permutation it induces on right cosets
            # The action is: coset Ht maps to coset Htg
            # We need to find which index j has Ht_j = Htg
            perm_list = []
            for i, t in enumerate(right_reps):
                tg = t * g
                # Find j such that tg and right_reps[j] are in the same right coset
                # This means tg * right_reps[j]^{-1} is in H
                for j, s in enumerate(right_reps):
                    if (tg * s.inverse()) in H:
                        perm_list.append(j)
                        break
            
            # Convert to permutation (Sage uses 1-based indexing for permutations)
            from sage.combinat.permutation import Permutation
            perm = Permutation([p + 1 for p in perm_list])
            
            # Compute the product over cycle representatives
            product = 1
            for cycle in perm.cycle_tuples(singletons=True):
                # Get cycle length and a representative
                cycle_length = len(cycle)
                t_index = cycle[0] - 1  # Convert back to 0-based
                t = right_reps[t_index]
                
                # Compute h = t g^{cycle_length} t^{-1}
                h = t * (g ** cycle_length) * t.inverse()
                
                # Multiply by χ(h)
                product *= self(h)
            
            tensor_induced_values.append(product)
        
        # Create the tensor-induced class function on G
        parent_G = FGClassFunctions(G)
        return parent_G.element_class(parent_G, tensor_induced_values)

    def homomorphism_pullback(self, f, H=None):
        """
        Return the pullback of this class function along a group homomorphism f: H -> G.

        This implements the functorial behavior of class functions: given a homomorphism
        f: H -> G and a class function chi on G, returns the class function chi ∘ f on H.
        This is a more general (functorial) version of the restrict method.

        INPUT:

        - ``f`` -- a group homomorphism from some group H to self._group (G).
                   This can be either:
                   * A Sage PermutationGroupMorphism object (which has a domain() method)
                   * Any callable that takes elements of H and returns elements of G
        - ``H`` -- (optional) the domain group of the homomorphism f. Required if f
                   doesn't have a domain() method.

        OUTPUT:

        A class function on H obtained by composing self with f.

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(3)
            sage: H = G.subgroup([G((1,2))])
            sage: RG = FGClassFunctions(G)
            sage: chi = RG.sign_character()  # sign character on S3
            sage: chi.values()
            [1, -1, 1]
            
            sage: # Method 1: Using a Sage group homomorphism
            sage: from sage.groups.perm_gps.permgroup_morphism import PermutationGroupMorphism_im_gens
            sage: inclusion = PermutationGroupMorphism_im_gens(H, G, H.gens())
            sage: chi_H = chi.homomorphism_pullback(inclusion)
            sage: chi_H.values()  # Should be [1, -1] since H = {id, (1,2)}
            [1, -1]
            
            sage: # Method 2: Using a simple function with explicit domain
            sage: def inclusion_func(h):
            ....:     return G(h)
            sage: chi_H2 = chi.homomorphism_pullback(inclusion_func, H)
            sage: chi_H2.values()
            [1, -1]
            sage: chi_H == chi_H2
            True

        TESTS::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(4)
            sage: H = G.subgroup([G((1,2)), G((3,4))])  # Klein four-group in S4
            sage: RG = FGClassFunctions(G)
            sage: chi = RG.trivial_character()  # Use trivial character for reliable test
            
            sage: # Using inclusion homomorphism
            sage: from sage.groups.perm_gps.permgroup_morphism import PermutationGroupMorphism_im_gens
            sage: inclusion = PermutationGroupMorphism_im_gens(H, G, H.gens())
            sage: chi_H = chi.homomorphism_pullback(inclusion)
            sage: chi_H.degree()  # Should equal chi.degree() = 1
            1

            sage: # Compare with restrict method when f is inclusion
            sage: chi_restricted = chi.restrict(H)
            sage: chi_H == chi_restricted
            True
            
            sage: # Test with sign character too
            sage: sign_chi = RG.sign_character()
            sage: sign_chi_H = sign_chi.homomorphism_pullback(inclusion)
            sage: sign_chi_restricted = sign_chi.restrict(H)
            sage: sign_chi_H == sign_chi_restricted
            True
        """
        # Determine the domain group H from the homomorphism f or the parameter
        if H is None:
            if hasattr(f, 'domain'):
                H = f.domain()
            elif hasattr(f, '_domain'):
                H = f._domain
            else:
                raise ValueError("Cannot determine domain group H from homomorphism f. "
                               "Either provide H as a parameter, or use a homomorphism object "
                               "that has a 'domain()' method (like PermutationGroupMorphism).")
        
        # Get representatives of conjugacy classes of H
        H_conjugacy_classes = H.conjugacy_classes()
        H_representatives = [cc.representative() for cc in H_conjugacy_classes]
        
        # Compute the values of the pulled-back class function
        # For each conjugacy class representative h in H, compute self(f(h))
        pullback_values = []
        for h in H_representatives:
            fh = f(h)  # Apply the homomorphism
            value = self(fh)  # Evaluate the class function at f(h)
            pullback_values.append(value)
        
        # Create the parent ring for class functions on H
        parent_H = FGClassFunctions(H)
        return parent_H.element_class(parent_H, pullback_values)

    def exterior_power(self, n):
        """
        Return the antisymmetrized product of self with itself n times.

        INPUT:

        - ``n`` -- positive integer

        OUTPUT: 

        The n-th antisymmetrized power of self as a FGClassFunction

        EXAMPLES::

            sage: from admcycles.class_functions import FGClassFunctions
            sage: G = SymmetricGroup(4)
            sage: R = FGClassFunctions(G)
            sage: chi = R([3, 1, -1, 0, -1])
            sage: p = chi.exterior_power(3)   # the highest antisymmetric power for a 3-d character
            sage: p
            Class function with values [1, -1, 1, 1, -1]
            sage: p.values()
            [1, -1, 1, 1, -1]
            sage: # For a 3-dimensional character, the 3rd exterior power is the determinant character
            sage: # We can verify this is correct by checking it matches the expected values
            sage: p.values() == [1, -1, 1, 1, -1]
            True

            sage: # Test with a simple character
            sage: G = SymmetricGroup(3)
            sage: R = FGClassFunctions(G)
            sage: chi = R.sign_character()
            sage: chi.exterior_power(1) == chi
            True
            sage: chi.exterior_power(2).values()  # Exterior square of 1-d character is zero
            [0, 0, 0]

            sage: # Test with standard character
            sage: std = R.standard_character()
            sage: std.values()
            [2, 0, -1]
            sage: ext2 = std.exterior_power(2)
            sage: ext2.values()
            [1, -1, 1]
        """
        if n < 0:
            raise ValueError("n must be a non-negative integer")
        if n == 0:
            return self.parent().one()
        
        # Use the Sage ClassFunction exterior_power method
        result = self._cf.exterior_power(n)
        return self.__class__(self.parent(), result.values())


# Set the Element class
FGClassFunctions.Element = FGClassFunction


def test_FGClassFunctions():
    """
    Test the FGClassFunctions implementation.

    EXAMPLES::

        sage: from admcycles.class_functions import test_FGClassFunctions
        sage: test_FGClassFunctions()
        Creating symmetric group S3...
        Creating ring of class functions on S3...
        Getting irreducible characters...
        Number of irreducible characters: 3
        Character 0: [1, -1, 1]
        Character 1: [2, 0, -1]
        Character 2: [1, 1, 1]
        <BLANKLINE>
        Testing regular character...
        Regular character: [6, 0, 0]
        <BLANKLINE>
        Testing specialized characters...
        Trivial character: [1, 1, 1]
        Sign character: [1, -1, 1]
        Standard character: [2, 0, -1]
        <BLANKLINE>
        Testing negation...
        sign = [1, -1, 1]
        -sign = [-1, 1, -1]
        <BLANKLINE>
        Creating polynomial ring in 2 variables...
        Creating polynomials with class function coefficients...
        f = x + y
        g = (Class function with values [1, -1, 1])*x^2 + (Class function with values [2, 0, -1])*y
        <BLANKLINE>
        Multiplying polynomials...
        h = f*g = (Class function with values [1, -1, 1])*x^3 + (Class function with values [1, -1, 1])*x^2*y + (Class function with values [2, 0, -1])*x*y + (Class function with values [2, 0, -1])*y^2
        'Test completed successfully!'
    """
    from sage.groups.perm_gps.permgroup_named import SymmetricGroup
    from sage.rings.polynomial.polynomial_ring_constructor import PolynomialRing
    print("Creating symmetric group S3...")
    G = SymmetricGroup(3)

    print("Creating ring of class functions on S3...")
    R = FGClassFunctions(G)

    print("Getting irreducible characters...")
    chars = R.irreducible_characters()

    print(f"Number of irreducible characters: {len(chars)}")
    for i, chi in enumerate(chars):
        print(f"Character {i}: {chi.values()}")

    # Test the regular character
    print("\nTesting regular character...")
    reg = R.regular_character()
    print(f"Regular character: {reg.values()}")

    # Test specialized characters
    print("\nTesting specialized characters...")
    trivial = R.trivial_character()
    sign = R.sign_character()
    std = R.standard_character()
    print(f"Trivial character: {trivial.values()}")
    print(f"Sign character: {sign.values()}")
    print(f"Standard character: {std.values()}")

    # Test negation
    print("\nTesting negation...")
    neg_sign = -sign
    print(f"sign = {sign.values()}")
    print(f"-sign = {neg_sign.values()}")

    print("\nCreating polynomial ring in 2 variables...")
    P = PolynomialRing(R, 'x, y')
    x, y = P.gens()

    print("Creating polynomials with class function coefficients...")
    f = x + trivial * y
    g = sign * x**2 + std * y

    print(f"f = {f}")
    print(f"g = {g}")

    print("\nMultiplying polynomials...")
    h = f * g
    print(f"h = f*g = {h}")

    return "Test completed successfully!"
