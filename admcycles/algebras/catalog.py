r"""
Catalog of Frobenius algebras

The ``frobenius_algebras`` object may be used to access various Frobenius algebras
currently implemented in admcycles.

- :class:`frobenius_algebras.Trivial <admcycles.algebras.trivial_frobenius_algebra>'
- :class:`frobenius_algebras.Chiodo <admcycles.algebras.chiodo_frobenius_algebra.ChiodoFrobeniusAlgebra>`
- :class:`frobenius_algebras.Witten1 <admcycles.algebras.witten_frobenius_algebra.Witten1FrobeniusAlgebra>`
- :class:`frobenius_algebras.Witten2 <admcycles.algebras.witten_frobenius_algebra.Witten2FrobeniusAlgebra>`
"""

from sage.misc.lazy_import import lazy_import

lazy_import('admcycles.algebras.trivial_frobenius_algebra', 'TrivialFrobeniusAlgebra')
lazy_import('admcycles.algebras.chiodo_frobenius_algebra', 'ChiodoFrobeniusAlgebra', 'Chiodo')
lazy_import('admcycles.algebras.witten_frobenius_algebra', 'Witten1FrobeniusAlgebra', 'Witten1')
lazy_import('admcycles.algebras.witten_frobenius_algebra', 'Witten2FrobeniusAlgebra', 'Witten2')

del lazy_import