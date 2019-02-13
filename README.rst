admcycles
=========

admcycles is a `SageMath https://www.sagemath.org`_ module to compute with
the tautological ring of the moduli spaces of complex curves.

Usage, installation
-------------------

If you want to install the package, you first need to clone the project.
Then you have two choices:

- either you run ``sage`` inside the admcycles repository any time you
  want to use ``admcycles``

- or you install the package via::

      $ sage -pip install git+https://gitlab.com/jo314schmitt/admcycles --user

  the option ``--user`` is optional but installs the module in the
  user space instead of on the system.

Example
-------

A simple computation::

   sage: from admcycles import *

   sage: t1 = 3*sepbdiv(1,(1,2),3,4) - psiclass(4,3,4)^2
   sage: t1
   Graph :      [1, 2] [[1, 2, 5], [3, 4, 6]] [(5, 6)]
   Polynomial : 3*
   <BLANKLINE>
   Graph :      [3] [[1, 2, 3, 4]] []
   Polynomial : (-1)*psi_4^2

Build documentation
-------------------

To build the documentation, go in the repository docs/ and
then run in a console

    $ sage -sh
    (sage-sh)$ make html
    (sage-sh)$ exit

The documentation is then available in docs/build/

Running doctests
----------------

To run doctests, use the following command

    $ sage -t --force-lib admcycles/

If it succeeds, you should see a message

    ----------------------------------------------------------------------
    All tests passed!
    ----------------------------------------------------------------------
