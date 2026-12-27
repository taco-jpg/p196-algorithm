function comparePhase36PublishedForests(input,sources){
 const checks=[],ck=(name,p)=>{checks.push({name,pass:!!p});if(!p)throw Error(name);},ds={};
 for(const r of sources){
  const ns=/^namespace (\S+)/m.exec(r.text)?.[1];ck("namespace."+r.key,!!ns);
  const starts=[...r.text.matchAll(/^(?:def|abbrev|theorem|end\b|#print)/gm)].map(m=>m.index);
  for(let j=0;j<starts.length;j++){
   const full=r.text.slice(starts[j],starts[j+1]??r.text.length).trimEnd();
   const m=/^def ([A-Za-z0-9_]+)\s*:\s*(PrefixTree|Forest)\s*:=\s*/.exec(full);if(!m)continue;
   const name=ns+"."+m[1];ck("unique."+name,!ds[name]);
   ds[name]={name,namespace:ns,kind:m[2],body:full.slice(m[0].length).trim(),full,source:r.pin};
  }
  if(r.key==="stops"){
   const begin=r.text.indexOf("def oneStops "),end=r.text.indexOf("\ndef ",begin+1),full=r.text.slice(begin,end<0?r.text.length:end);
   const branches=[...full.matchAll(/^  \| ([0-9]+|_) => ([^\n]*)/gm)],selected=branches.find(x=>x[1]==="36")||branches.find(x=>x[1]==="_");
   ck("exact_oneStops36_branch",!!selected);
   ds[ns+".oneStops36"]={name:ns+".oneStops36",namespace:ns,kind:"Forest",body:selected[2],full,selected_branch:selected[0],source:r.pin};
  }
 }
 const memo={};
 function mem(name){
  if(memo[name])return memo[name];
  const d=ds[name];ck("source_present."+name,!!d);
  const tokens=d.body.match(/\.(?:node|empty|join|leaf)|[A-Za-z_][A-Za-z_0-9.]*|[0-9]+|[()[\],]/g)||[];
  ck("full_token_coverage."+name,tokens.join("")===d.body.replace(/\s/g,""));let k=0;
  function walk(){
   const tok=tokens[k++];
   if(tok==="("){const v=walk();ck("paren."+name+"."+k,tokens[k++]===")");return v;}
   if(tok===".empty")return [];
   if(tok===".leaf")return walk();
   if(tok===".join")return walk().concat(walk());
   if(tok===".node"){
    const left=walk(),q=[];ck("list_start."+name+"."+k,tokens[k++]==="[");
    while(tokens[k]!=="]"){const n=tokens[k++];if(n!==","){ck("nat."+name+"."+k,/^[0-9]+$/.test(n));q.push(Number(n));}}
    k++;const right=walk();return left.concat([q],right);
   }
   const ref=tok?.startsWith("W20ScalarT240.")?tok:tok?.includes(".")?"W20ScalarT240."+tok:d.namespace+"."+tok;
   return mem(ref).slice();
  }
  const rows=walk();ck("complete_expression."+name,k===tokens.length);return memo[name]=rows;
 }
 const names=["W20ScalarT240.Terminal22TenOneEightEighteenNextColumn.pTree36","W20ScalarT240.Terminal22PersistentColumnFiveCut.nTree36","W20ScalarT240.Terminal22TenOneFiveEighteenColumn.rTree36","W20ScalarT240.Terminal22PersistentTwoColumnFourCut.aTree36","W20ScalarT240.Terminal22PersistentThreeColumnFourCut.aTree36","W20ScalarT240.Terminal22Preimage171Earlier.aTree36","W20ScalarT240.Terminal22Preimage171Earlier.oneTree36","W20ScalarT240.Terminal22Selected16Free65.oneStops36"];
 const forests=names.map(n=>({name:n,source:ds[n].source,rows:mem(n)}));
 const unique=new Set(input.map(q=>JSON.stringify(q)));ck("exact42_input_rows",input.length===42&&unique.size===42&&input.every(q=>q.length===10));
 const results=input.map((q,i)=>({ordinal:i,row:q,bindings:forests.filter(f=>f.rows.some(p=>JSON.stringify(p)===JSON.stringify(q))).map(f=>({name:f.name,source:f.source,member_index:f.rows.findIndex(p=>JSON.stringify(p)===JSON.stringify(q))}))}));
 return {schema:"p196-phase36-published-provider-literal-lookup-v1",status:"COMPLETE_EXACT_LITERAL_MEMBERSHIP_ONLY",counts:{checks:checks.length,input_rows:42,published_provider_rows:forests.find(f=>f.name.endsWith("Earlier.oneTree36")).rows.length,FREE65_oneStops36_rows:forests.at(-1).rows.length,bound_to_published_earlier:results.filter(r=>r.bindings.some(b=>b.name.endsWith("Earlier.oneTree36"))).length,bound_to_FREE65_stop:results.filter(r=>r.bindings.some(b=>b.name.endsWith("Free65.oneStops36"))).length},results,forests,complete_used_definitions:Object.values(ds).filter(d=>memo[d.name]),checks,actions:{physical_predicate_evaluations:0,recurrence_or_feasibility_calls:0,old_attempt_reads:0,Lean_invocations:0},qualification:"Exact published literal membership only. A FREE65 stop is an outstanding provider obligation, not an exclusion theorem. No inference about unobserved4238 internal descendants."};
}
