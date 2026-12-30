function auditInitialFree65Membership(freshSource, freeSource, stopsSource, integrity) {
  "use strict";
  const expected = [
    ["fresh", freshSource, "3c2a504a21dea02c88beded8a5ed2d58aa58d9e1", 82990, "682df9c81aac4872eb7593521046d4e0061872569d0d59c4b1cbde1f3f3bc212"],
    ["free", freeSource, "0f23751d89dd8da0b6b8f2588c5b3ac2e8dc1758", 2738, "94777d6a95af7782fa7f1813f8e149fd55c89019cf1697d42304a0c138f41cb8"],
    ["stops", stopsSource, "6c4220a2762856acd21d360e019ced89c2e5785b", 36624, "d91b6437933e3abddf5e1b9b4e5d616f732b95da33f566473bee864bd8974b39"]
  ];
  const inputs = expected.map(([name,text,git,bytes,sha]) => {
    const pin=integrity.pin(text);
    if(pin.git_blob!==git || pin.bytes!==bytes || pin.sha256!==sha) throw new Error("PIN_MISMATCH:"+name);
    return {name,pin};
  });
  function declaration(text,name) {
    const needle="def "+name;
    const begin=text.indexOf(needle);
    if(begin<0 || text.indexOf(needle,begin+needle.length)>=0) throw new Error("DECLARATION_IDENTITY:"+name);
    const next=text.indexOf("\ndef ",begin+needle.length);
    const endNamespace=text.indexOf("\nend ",begin+needle.length);
    const end=next<0?endNamespace:Math.min(next,endNamespace<0?text.length:endNamespace);
    if(end<begin)throw new Error("DECLARATION_END:"+name);
    const full=text.slice(begin,end).trimEnd();
    return {name,start:begin,end:begin+full.length,full,pin:integrity.pin(full)};
  }
  function literalTree(d) {
    const sep=d.full.indexOf(":=");
    if(sep<0)throw new Error("TREE_ASSIGNMENT");
    const text=d.full.slice(sep+2); let pos=0,nodes=0;
    function ws(){while(/\s/.test(text[pos]||"")&&pos<text.length)pos++;}
    function token(value){ws();if(text.slice(pos,pos+value.length)!==value)throw new Error("TOKEN:"+value+":"+pos);pos+=value.length;}
    function row(){
      ws();const start=pos;token("[");const values=[];
      for(;;){
        ws();const m=/^[0-9]+/.exec(text.slice(pos));if(!m)throw new Error("NAT:"+pos);
        const value=Number(m[0]);if(!Number.isSafeInteger(value)||value>18)throw new Error("NAT_RANGE");
        values.push(value);pos+=m[0].length;ws();
        if(text[pos]==="]"){pos++;break;}token(",");
      }
      if(values.length!==14)throw new Error("DEPTH");
      return {row:values,source_start:d.start+sep+2+start,source_end:d.start+sep+2+pos};
    }
    function tree(depth){
      if(depth>32)throw new Error("TREE_DEPTH");ws();
      if(text[pos]==="("){token("(");const result=tree(depth+1);token(")");return result;}
      if(text.slice(pos,pos+6)===".empty"){token(".empty");return [];}
      token(".node");const left=tree(depth+1);const middle=row();const right=tree(depth+1);
      nodes++;if(nodes>2000)throw new Error("NODE_LIMIT");
      return left.concat([middle],right);
    }
    const rows=tree(0);ws();if(pos!==text.length)throw new Error("TRAILING_SOURCE");
    if(nodes!==rows.length)throw new Error("NODE_COUNT");
    return rows;
  }
  function cmp(a,b){for(let i=0;i<Math.min(a.length,b.length);i++){if(a[i]!==b[i])return a[i]-b[i];}return a.length-b.length;}
  const freshDecl=declaration(freshSource,"fresh25Tree");
  const freeDecl=declaration(freeSource,"freshTree25");
  const fresh=literalTree(freshDecl), free=literalTree(freeDecl);
  for(const [name,rows] of [["fresh",fresh],["free",free]]){
    for(let i=1;i<rows.length;i++)if(cmp(rows[i-1].row,rows[i].row)>=0)throw new Error("ORDER_OR_DUPLICATE:"+name);
  }
  const stopDeclarations=["oneStops","twoStops","threeStops"].map(name=>{
    const d=declaration(stopsSource,name);
    const clauses=[...d.full.matchAll(/^\s*\|\s*(\d+)\s*=>/gm)].map(m=>Number(m[1]));
    if(new Set(clauses).size!==clauses.length || clauses.includes(25))throw new Error("STOP25_NOT_EMPTY:"+name);
    if(!/\| _ => \.leaf \.empty\s*$/.test(d.full))throw new Error("STOP_DEFAULT:"+name);
    return {name,pin:d.pin,source_start:d.start,source_end:d.end,explicit_phases:clauses,at25:[]};
  });
  const freeSet=new Set(free.map(x=>JSON.stringify(x.row)));
  const freshSet=new Set(fresh.map(x=>JSON.stringify(x.row)));
  const included=fresh.filter(x=>freeSet.has(JSON.stringify(x.row)));
  const uncovered=fresh.filter(x=>!freeSet.has(JSON.stringify(x.row)));
  return {
    schema:"p196-selected16-initial-free65-literal-inclusion-audit-v1",
    status:"LITERAL_COMPARISON_ONLY_NO_TRANSITION_OR_CLASSIFICATION",
    inputs,
    declarations:[freshDecl,freeDecl].map(({name,start,end,pin})=>({name,start,end,pin})),
    stop_declarations:stopDeclarations,
    counts:{fresh25:fresh.length,free65_25:free.length,intersection:included.length,uncovered:uncovered.length,free_not_fresh:free.filter(x=>!freshSet.has(JSON.stringify(x.row)))).length},
    first_uncovered_lexicographic:uncovered[0]||null,
    inclusion_holds:uncovered.length===0,
    qualification:[
      "This compares only immutable authored literal rows and empty phase25 stop clauses.",
      "It does not evaluate partialRaw, partialEdgeB, gates, a transition, a classifier or a Lean proof.",
      "Failure refutes only the proposed universal literal inclusion, not any actual capsB trajectory theorem.",
      "The actual residual branch, packed-code premise and all shorter provider obligations remain explicit."
    ],
    actions:{host:false,network_in_function:false,compiler:false,proof_evaluation:false,transition_evaluation:false,classifier:false,query:false}
  };
}
