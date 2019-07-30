r"""
This should be removed

Instead the program should use cached_function/cached_method that
implements much better caching.
"""
cache_dict = {}

def capply(f, *args):
  return f(*args)
  global cache_dict
  key = (f.__name__, args)
  if key not in cache_dict:
    cache_dict[key] = [f(*args),1] #apply(f, args)
  else:
    cache_dict[key][1]+=1  
  return cache_dict[key][0]

def clear_cache():
  global cache_dict
  cache_dict = {}
