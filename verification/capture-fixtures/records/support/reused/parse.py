def parse(raw):
    def unique(items):
        result={}
        for key,value in items:
            need(key not in result,"Duplicate JSON key")
            result[key]=value
        return result
    def nonfinite(value):
        raise ValueError("Nonfinite JSON")
    return json.loads(raw,object_pairs_hook=unique,parse_constant=nonfinite)
