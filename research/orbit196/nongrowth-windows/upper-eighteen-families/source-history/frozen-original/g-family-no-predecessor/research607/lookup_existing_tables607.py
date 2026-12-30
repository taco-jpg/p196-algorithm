from pathlib import Path
import hashlib,json,re

ROOT=Path('/workspace/scratch/p196-manager599-recovery-20261229/ten_ancestor_research/reuse607')
ROOT.mkdir(parents=True,exist_ok=True)
def binding(path):
    raw=path.read_bytes()
    return {'path':str(path),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}
class ExistingTree:
    def __init__(self,root_path,root_name,data_glob):
        self.root_path=root_path;self.root_name=root_name
        self.data_paths=list(root_path.parent.glob(data_glob))
        self.definitions={};self.inputs={};self.trace=[]
    def definition(self,name):
        if name in self.definitions:return self.definitions[name]
        paths=[self.root_path] if name==self.root_name else self.data_paths
        for path in paths:
            text=path.read_text()
            m=re.search(r'^def\s+'+re.escape(name)+r'\s*:\s*CodeTree\s*:=\s*(.+)$',text,re.M)
            if not m:continue
            expression=m.group(1)
            tokens=re.findall(r'\.node|\.empty|[A-Za-z_][A-Za-z_0-9]*|[0-9]+|[()]',expression)
            if ''.join(tokens)!=re.sub(r'\s+','',expression):raise ValueError('Unrecognized syntax')
            cursor=0
            def parse():
                nonlocal cursor
                token=tokens[cursor];cursor+=1
                if token=='(':
                    result=parse()
                    assert tokens[cursor]==')';cursor+=1
                    return result
                if token=='.empty':return None
                if token=='.node':
                    key=int(tokens[cursor]);rank=int(tokens[cursor+1]);cursor+=2
                    left=parse();right=parse()
                    return (key,rank,left,right)
                return token
            tree=parse();assert cursor==len(tokens)
            self.definitions[name]=tree;self.inputs[str(path)]=binding(path)
            return tree
        raise KeyError(name)
    def lookup(self,code):
        node=self.definition(self.root_name)
        while True:
            if isinstance(node,str):
                self.trace.append({'definition':node})
                node=self.definition(node);continue
            if node is None:
                self.trace.append({'result':'none'})
                return None
            key,rank,left,right=node
            self.trace.append({'key':key,'rank':rank,'direction':'left' if code<key else 'right' if key<code else 'equal'})
            if code==key:return rank
            node=left if code<key else right

def code(word):
    n=1
    for digit in word:n=19*n+digit
    return n

queries=[
 ('W3_fset',[1,3,0],Path('/workspace/scratch/81fb968c780c/publication-tree/lean/P196/Agent124ForwardInvariant/A124W3Tree.lean'),'fset','A124W3Data*.lean'),
 ('F5_rank',[1,3,0,12,8],Path('/workspace/scratch/431c7bc01f16/u18_f5_607/native/P196/Agent124FourDigit/A124F5Tree.lean'),'ranks','A124F5Data*.lean')
]
results=[]
for name,word,path,root_name,pattern in queries:
    tree=ExistingTree(path,root_name,pattern)
    key=code(word);rank=tree.lookup(key)
    results.append({'name':name,'word':word,'wordCode':key,'lookup':rank,
       'lookup_result':'none' if rank is None else {'some':rank},
       'trace':tree.trace,'exact_source_inputs':list(tree.inputs.values())})
report={'status':'SOURCE_TABLE_LOOKUP_ONLY_NOT_A_NEW_LEAN_GATE',
 'scope':'Exactly two fixed lookups in existing accepted data. No inverse enumeration, table regeneration, compiler or checker call.',
 'wordCode_source':'SevenColumn.Certificate.wordCode w = w.foldl (fun a d =>19*a+d) 1',
 'lookup_source':'Agent124.CodeCert.lookupC follows left if code<key, right if key<code, otherwise some rank.',
 'results':results,'native_calls':0,'provider_mutations':0}
text=json.dumps(report,indent=2)+'\n';(ROOT/'TABLE_LOOKUPS.json').write_text(text)
print(json.dumps({'results':[{'name':r['name'],'word':r['word'],'wordCode':r['wordCode'],'lookup_result':r['lookup_result'],'trace_nodes':len(r['trace']),'source_files':len(r['exact_source_inputs'])} for r in results],'report_binding':binding(ROOT/'TABLE_LOOKUPS.json')}))
