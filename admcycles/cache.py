r"""
This should be removed

Instead the program should use cached_function/cached_method that
implements much better caching.
"""
cache_dict = {}

def capply(f, *args):
  global cache_dict
  key = (f.func_name, args)
  if not cache_dict.has_key(key):
    cache_dict[key] = f(*args) #apply(f, args)
  return cache_dict[key]

def clear_cache():
  global cache_dict
  cache_dict = {}
