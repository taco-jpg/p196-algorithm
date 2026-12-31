function inspect(inputs,pin){
  const checks=[];
  const need=(ok,name,detail=null)=>{checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name);};
  for(const f of inputs.files){const p=pin(f.body);need(p.blob===f.pin.git_blob&&p.bytes===f.pin.bytes&&p.sha256===f.pin.sha256,"exact_source:"+f.module);}
  const by=Object.fromEntries(inputs.files.map(f=>[f.module,f.body]));
  const base="P196.Agent124ForwardInvariant.";
  const decls={};
  for(const name of ["A124W3Tree","A124W3Data000","A124W3Data001"]){
    for(const m of by[base+name].matchAll(/^def (\w+) : CodeTree := (.+)$/gm))decls[m[1]]=m[2];
  }
  need(Object.keys(decls).length===17,"literal_tree_and_16_leaves");
  const lex=s=>{const a=s.match(/\.node|\.empty|\(|\)|[0-9]+|[A-Za-z][A-Za-z0-9_]*/g)||[];need(a.join("")===s.replace(/\s/g,""),"tree_lexical_cover");return a;};
  const memo={};
  const parse=name=>{
    if(memo[name])return memo[name];
    need(Object.hasOwn(decls,name),"defined_tree:"+name);
    const tok=lex(decls[name]);let i=0;
    const go=()=>{
      if(tok[i]==="("){i++;const n=go();need(tok[i++]===")","tree_close:"+name);return n;}
      if(tok[i]===".empty"){i++;return null;}
      if(tok[i]===".node"){
        i++;const key=Number(tok[i++]),rank=Number(tok[i++]);
        need(Number.isSafeInteger(key)&&Number.isSafeInteger(rank),"tree_natural_fields");
        return {key,rank,left:go(),right:go()};
      }
      const ref=tok[i++];need(/^leaf[0-9]+$/.test(ref),"tree_reference");return {ref};
    };
    const root=go();need(i===tok.length,"whole_tree_decl:"+name);memo[name]=root;return root;
  };
  const code=inputs.word.reduce((a,d)=>19*a+d,1);
  need(code===7229,"exact_wordCode_109");
  let node=parse("fset"), path=[];
  while(node){
    if(node.ref){path.push(node.ref);node=parse(node.ref);continue;}
    path.push(node.key);
    if(code===node.key){need(node.rank===0,"lookup_returns_some_zero");return {checks,word:inputs.word,code,result:{some:node.rank},path,qualification:"One lookup in the unchanged accepted tree data. No closure, orbit, proof, or physical-realizability computation."};}
    node=code<node.key?node.left:node.right;
  }
  throw Error("expected word is not found");
}
