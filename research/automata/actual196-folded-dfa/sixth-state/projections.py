"""Turn checked, pairwise distinct prefixes into slot names for the budget search."""
from pathlib import Path
import json
import sys
from capacities import HERE, actual, audit

data = json.loads((HERE/'capacities.json').read_text())
audit(data, sorted({w[:i] for w in actual[:96] for i in range(min(13,len(w)))}))
result = {}
for key,row in data['tables'].items():
    cliques = [dict(state=int(i),prefixes=c) for i,c in sorted(row['groups'].items())]
    result[key] = dict(base_states=row['size'],bound=row['minimum'],cliques=cliques)
Path(sys.argv[1]).write_text(json.dumps(result,sort_keys=True,separators=(',',':'))+'\n')
