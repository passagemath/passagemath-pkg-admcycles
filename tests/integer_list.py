#*****************************************************************************
#       Copyright (C) 2023 Vincent Delecroix <vincent.delecroix@u-bordeaux.fr>
#
#  Distributed under the terms of the GNU General Public License (GPL)
#  as published by the Free Software Foundation; either version 2 of
#  the License, or (at your option) any later version.
#                  https://www.gnu.org/licenses/
#*****************************************************************************

import unittest

from admcycles.integer_list import integer_lists_lex_first, integer_lists_lex_last, integer_lists_lex_next, integer_lists_lex_prev

class TestIntegerListsLex(unittest.TestCase):
    def test_next_prev(self):
        test_cases = [(1, 1, [1, 1, 1]),
                      (0, 2, [1, 1, 1]),
                      (2, 2, [2, 2]),
                      (2, 3, [1, 2, 1, 2]),
                      (3, 3, [1, 2, 1, 2]),
                      (3, 5, [4, 4, 4, 4])]
        for min_sum, max_sum, ceiling in test_cases:
            l = []
            integer_lists_lex_first(l, min_sum, max_sum, ceiling)
            ans1 = [l[:]]
            while integer_lists_lex_next(l, min_sum, max_sum, ceiling):
                ans1.append(l[:])

            l = []
            integer_lists_lex_last(l, min_sum, max_sum, ceiling)
            ans2 = [l[:]]
            while integer_lists_lex_prev(l, min_sum, max_sum, ceiling):
                ans2.append(l[:])

            self.assertListEqual(ans1, ans2[::-1], 'min_sum={} max_sum={} ceiling={}'.format(min_sum, max_sum, ceiling))

if __name__ == '__main__':
    unittest.main(verbosity=2)
