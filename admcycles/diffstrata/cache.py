r"""
Cache of computations of top xi evaluations and various evaluation of tautological classes.
"""

from ast import literal_eval

from admcycles.diffstrata.adm_eval_cache import ADM_EVAL_CACHE
from admcycles.diffstrata.xi_cache import XI_TOP_CACHE

class Cache(dict):
    r"""
    Custom cache with functionalities for updating from ``.sobj`` files.
    """
    def __init__(self, values=None, filename='filename.sobj'):
        self._filename = filename
        if values is None:
            self._default = {}
            dict.__init__(self)
        else:
            self._default = values.copy()
            dict.__init__(self, values)

    def reset_default(self):
        r"""
        TESTS::

            sage: from admcycles.diffstrata.cache import Cache
            sage: C = Cache({1: 'ein', 2: 'zwei'})
            sage: C[3] = 'drei'
            sage: sorted(C.keys())
            [1, 2, 3]
            sage: C.reset_default()
            sage: sorted(C.keys())
            [1, 2]
        """
        self.clear()
        self.update(self._default)

    def update_from_sobj_file(self, filename=None):
        r"""
        Update the values of this dictionary from a ``.sobj`` file.
        """
        if filename is None:
            filename = self._filename
        sage.misc.persist.load(filename)

    def diff(self):
        cache = self.copy()
        for key in self._default:
            del cache[key]
        return cache

    def save_to_sobj_file(self, filename=None, only_diff=True):
        r"""
        Save the values of this dictionary to a ``.sobj`` file.
        """
        if filename is None:
            filename = self._filename
        cache = self.diff() if only_diff else self.copy()
        sage.misc.persist.save(cache, filename)

class FakeCache(Cache):
    r"""
    A cache where ``__setitem__`` does not do anything.

    This is intended for benchmarking when cache is deactivated.

    TESTS::

        sage: from admcycles.diffstrata.cache import FakeCache
        sage: C = FakeCache()
        sage: C[3] = 'trois'
        sage: C
        {}
    """
    def __setitem__(self, key, value):
        pass

ADM_EVALS = Cache(ADM_EVAL_CACHE, 'adm_evals.sobj')
TOP_XIS = Cache(XI_TOP_CACHE, 'top_xis.sobj')

# TODO: this function is broken, see
# https://gitlab.com/jo314schmitt/admcycles/-/issues/34
def list_top_xis(xi_dict=TOP_XIS):
    """
    A generator for decyphering LevelStratum.dict_key

    By default, the xi cache is used, alternatively a different
    cache dictionary may be specified.

    Args:
        xi_dict (dict, optional): cache dictionary. Defaults to ``TOP_XIS``.

    Yields:
        tuple: signature list, residue conditions, top xi evaluation
    """
    for key in sorted(xi_dict):
        sig_list, rcs = key
        yield (sig_list, rcs, xi_dict[key])

# TODO: this function is broken, see
# https://gitlab.com/jo314schmitt/admcycles/-/issues/34
def print_top_xis(xi_dict=TOP_XIS):
    """
    The top xi powers in the cache are printed in human-readable form.

    Alternatively, any valid xi cache dictionary may be specified.

    The dimensions of the table might have to be adapted to console size and
    complexity of the involved strata.

    Args:
        xi_dict (dict, optional): xi cache dictionary. Defaults to ``TOP_XIS``.
    """
    LEFT = 40
    MIDDLE = 45
    RIGHT = 13
    print('{:<{width}}'.format('Stratum', width=LEFT) + '|' +
        '{:<{width}}'.format(' Residue Conditions', width=MIDDLE) + '|' +
        '{:<{width}}'.format(' xi^dim', width=RIGHT))
    print('-'*(LEFT+MIDDLE+RIGHT))
    for sig_list, res_conds, xi in list_top_xis(xi_dict):
        if len(sig_list) == 1:
            sig = sig_list[0]
        else:
            sig = list(sig_list)
        if not res_conds:
            rcs = tuple()
        else:
            if len(res_conds) == 1:
                rcs = list(res_conds[0])
            else:
                rcs = [list(c) for c in res_conds]
        print('{:<{width}}'.format(str(sig), width=LEFT) + '| ' +
            '{:<{width}}'.format(str(rcs), width=MIDDLE-1) + '| ' +
            '{:<{width}}'.format(str(xi), width=RIGHT-1))

# TODO: this function is broken, see
# https://gitlab.com/jo314schmitt/admcycles/-/issues/35
def print_adm_evals(adm_dict=ADM_EVALS):
    """
    The cached evaluations are printed in human-readable form.

    Alternatively, any valid adm cache dictionary may be specified (see load_adm_evals
    for details on the format).

    The dimensions of the table might have to be adapted to console size and
    complexity of the involved strata.

    Args:
        adm_dict (dict, optional): evaluations cache dictionary. Defaults to None.
    """
    LEFT = 40
    MIDDLE = 45
    RIGHT = 13
    print('{:<{width}}'.format('Stratum', width=LEFT) + '|' +
        '{:<{width}}'.format(' Psis', width=MIDDLE) + '|' +
        '{:<{width}}'.format(' eval', width=RIGHT))
    print('-'*(LEFT+MIDDLE+RIGHT))
    for key in sorted(adm_dict, key=lambda k: k[1]):  # sort by stratum
        sig, psis = key
        value = adm_dict[key]
        dpsis = dict(psis)
        print('{:<{width}}'.format(str(sig), width=LEFT) + '| ' +
            '{:<{width}}'.format(str(dpsis), width=MIDDLE-1) + '| ' +
            '{:<{width}}'.format(str(value), width=RIGHT-1))

def jsonify_dict(d):
    json_dict = {}
    for k, v in d.items():
        json_dict[str(k)] = v
    return json_dict

def unjsonify_dict(json_dict):
    restored_dict = {}
    for k, v in json_dict.items():
        restored_dict[literal_eval(k)] = v
    return restored_dict
