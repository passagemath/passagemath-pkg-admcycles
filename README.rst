admcycles
=========

admcycles is a `SageMath https://www.sagemath.org`_ module to compute with
the tautological ring of the moduli spaces of complex curves.

Installation
------------

If you want to install the package, you first need to clone the project.
Then you have two choices:

- either you run ``sage`` inside the admcycles repository any time you
  want to use ``admcycles``

If you want to install the package, the method depends on how you did
install Sage. First you can either clone the repository::

  $ git clone https://gitlab.com/jo314schmitt/admcycles

and replace ``ADMCYCLES`` by ``admcycles`` in the commands below or
replace ``ADMCYCLES`` by ``git+https://gitlab.com/jo314schmitt/admcycles``.

Now:

- if you manually installed Sage by downloading it from the website or
  compiled it your self, then run::

      $ sage -pip install ADMCYCLES --user

- if you have archlinux and installed the sagemath package (via pacman),
  then run::

     $ pip2 install ADMCYCLES --user

- if you have Ubuntu or Debian and installed the sagemath package (via
  apt) then run::
  
     $ source /usr/share/sagemath/bin/sage-env
     $ pip install ADMCYCLES --user

In all the commands above, the option ``--user`` is optional and makes it so that
it will install the module into your user space. If you want a system install,
remove this option.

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

    $ sage -t --force-lib admcycles/ docs/source

If it succeeds, you should see a message

    ----------------------------------------------------------------------
    All tests passed!
    ----------------------------------------------------------------------

License
-------

admcycles is distributed under the terms of the GNU General Public License (GPL)
published by the Free Software Foundation; either version 2 of
the License, or (at your option) any later version. See http://www.gnu.org/licenses/.

Authors
-------

- `Aaron Pixton http://math.mit.edu/~apixton/`_
- `Johannes Schmitt https://people.math.ethz.ch/~schmittj/`_
- `Vincent Delecroix http://www.labri.fr/perso/vdelecro/`_
- `Jason van Zelm https://sites.google.com/view/jasonvanzelm`_
