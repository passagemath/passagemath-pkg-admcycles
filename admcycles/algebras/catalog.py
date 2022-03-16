r"""
Catalog of Frobenius algebras
"""

from sage.misc.lazy_import import lazy_import

lazy_import('admcycles.algebras.chiodo_frobenius_algebra', 'ChiodoFrobeniusAlgebra')
lazy_import('admcycles.algebras.witten_first_shift_frobenius_algebra', 'WittenfirstFrobeniusAlgebra')
lazy_import('admcycles.algebras.witten_second_shift_frobenius_algebra', 'WittensecondFrobeniusAlgebra')
lazy_import('admcycles.algebras.trivial_frobenius_algebra', 'TrivialFrobeniusAlgebra')

del lazy_import