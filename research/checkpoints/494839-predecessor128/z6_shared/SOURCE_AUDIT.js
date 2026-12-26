function auditZ6Sources(files,data,shared,index,H){
 const checks=[],trees=[],parts=[],includes=[],declarations=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(name,pass,details){checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});if(!pass)throw Error(name);}
 function parseTree(src){
  const toks=src.match(/\.empty|\.node|[()[\],]|\d+/g)||[];let at=0;
  const take=x=>{if(toks[at++]!==x)throw Error("tree token "+x);};
  const row=()=>{take("[");const q=[];while(toks[at]!=="]"){q.push(Number(toks[at++]));if(toks[at]===",")at++;else if(toks[at]!=="]")throw Error("row");}take("]");return q;};
  const go=()=>{if(toks[at]===".empty"){at++;return [];}take("(");take(".node");const l=go(),q=row(),r=go();take(")");return [...l,q,...r];};
  const out=go();if(at!==toks.length)throw Error("tree trailing tokens");return out;
 }
 function decls(path,t){
  const starts=[...t.matchAll(/^(private\s+)?(def|theorem)\s+([A-Za-z0-9_']+)/gm)];
  const ns=t.match(/^namespace (.+)$/m)?.[1];
  for(let i=0;i<starts.length;i++){
   const m=starts[i],start=m.index,limit=i+1<starts.length?starts[i+1].index:t.length;
   let block=t.slice(start,limit);const cut=block.search(/^#print|^end /m);if(cut>=0)block=block.slice(0,cut);
   block=block.replace(/\n+$/,"\n");
   let split;
   if(m[2]==="def")split=block.indexOf(":=");
   else{const by=block.match(/:=\s*by\b/);split=by?by.index:block.indexOf(":=");}
   check("declaration body delimiter "+path+":"+m[3],split>=0);
   const type=block.slice(0,split),body=block.slice(split);
   declarations.push({module:"P196.W20ScalarT240."+path.replace(".lean.txt",""),namespace:ns,path,name:m[3],kind:m[2],visibility:m[1]?"private":"public",source:index.files.find(x=>x.path===path),complete:H.pin(block),type:H.pin(type),body:H.pin(body),full_type:type});
  }
 }
 const specs=[
  {key:"short",base:"Terminal21TwelfthSixShort",ns:"Terminal21TwelfthSixShortLevels",prefix:"s",guard:"shortGuard",stages:data.first_cover.stages,initial:12,start:21,end:36},
  {key:"long",base:"Terminal21TwelfthSixLong",ns:"Terminal21TwelfthSixLongLevels",prefix:"l",guard:"lateGuard",stages:data.second_cover.stages,initial:13,start:21,end:53},
  {key:"third",base:"Terminal21TwelfthSixThird",ns:"Terminal21TwelfthSixThirdLevels",prefix:"t",guard:"lateGuard",stages:data.third_cover.stages.filter(s=>s.phase<=36),initial:14,start:21,end:36},
  {key:"shared",base:"Terminal36TwelfthOneTwoSix",ns:"Terminal36TwelfthOneTwoSixLevels",prefix:"shared",guard:"lateGuard",stages:shared.stages,initial:11,start:36,end:53}
 ];
 for(const sp of specs){
  for(let n=0;n<sp.stages.length;n++){
   const st=sp.stages[n],path=sp.base+"Tree"+st.phase+".lean.txt",text=files[path];
   const match=text.match(/^def ([A-Za-z0-9]+) : PrefixTree := (.+)$/m);check("tree declaration "+path,!!match);
   const literal=parseTree(match[2]),depth=sp.initial-(Math.floor((st.phase-1)/4)-Math.floor((sp.start-1)/4));
   check("complete saved tree "+path,eq(literal,st.states),{rows:literal.length});
   check("actual crop depth "+path,literal.every(q=>q.length===depth),{depth});
   check("bounded coefficients "+path,literal.every(q=>q.every(v=>Number.isInteger(v)&&v>=0&&v<=18)));
   check("unique saved rows "+path,new Set(literal.map(q=>q.join(","))).size===literal.length);
   check("saved lexical ordering "+path,literal.every((q,i)=>{if(!i)return true;const p=literal[i-1];for(let j=0;j<q.length;j++)if(p[j]!==q[j])return p[j]<q[j];return false;}));
   check("exact members alias "+path,text.includes("def "+sp.prefix+"At"+st.phase+" : List (List Nat) := members "+sp.prefix+"Tree"+st.phase));
   if(n){
    const prev=sp.stages[n-1],seen=new Map();let valid=true;
    for(const e of st.edges){if(!Array.isArray(e)||e.length!==3||!e.every(Number.isInteger)||e[0]<0||e[0]>=prev.states.length||e[1]<0||e[1]>1||e[2]<0||e[2]>=st.states.length)valid=false;const key=e[0]+","+e[1];if(seen.has(key)&&seen.get(key)!==e[2])valid=false;seen.set(key,e[2]);}
    check("saved edge index bounds and unique output "+path,valid,{recorded_edges:st.edges.length,transition_arithmetic_evaluated:false});
   }
   trees.push({cover:sp.key,phase:st.phase,module:sp.base+"Tree"+st.phase,rows:literal.length,depth,source:index.files.find(x=>x.path===path),saved_rows:H.pin(JSON.stringify(st.states)+"\n"),parsed_rows:H.pin(JSON.stringify(literal)+"\n"),exact:true});
   if(st.phase===sp.end)continue;
   const pp=sp.base+"Step"+st.phase+".lean.txt",src=files[pp],parsed=[...src.matchAll(/^private def (part\d+) : List \(List Nat\) := (.+)$/gm)].map(m=>({name:m[1],rows:JSON.parse(m[2])}));
   check("complete eight-row partition "+pp,eq(parsed.flatMap(p=>p.rows),st.states));
   check("bounded partition widths "+pp,parsed.length===Math.ceil(st.states.length/8)&&parsed.every(p=>p.rows.length>0&&p.rows.length<=8));
   check("only adjacent tree imports "+pp,eq([...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.W20ScalarT240."+sp.base+"Tree"+st.phase,"P196.W20ScalarT240."+sp.base+"Tree"+(st.phase+1)]));
   for(const p of parsed){
    const exact="private theorem "+p.name+"_step :\n    treeStepClaim "+st.phase+" "+p.name+" "+sp.prefix+"Tree"+(st.phase+1)+" ("+sp.guard+" "+(st.phase+1)+") := by\n  unfold treeStepClaim\n  decide +kernel";
    check("exact kernel piece "+pp+":"+p.name,src.includes(exact),{rows:p.rows.length});
   }
   const typename="treeStepClaim "+st.phase+" "+sp.prefix+"At"+st.phase+" "+sp.prefix+"Tree"+(st.phase+1)+" ("+sp.guard+" "+(st.phase+1)+")";
   check("full aggregate statement "+pp,src.includes("theorem "+sp.key+"Step"+st.phase+" : "+typename+" := by"));
   if(parsed.length>1){
    const block=src.slice(src.indexOf("  have partition :"));
    const quoted=block.slice(0,block.indexOf(" := by rfl")).match(/part\d+/g)||[];
    check("exact partition rfl names "+pp,eq(quoted,parsed.map(p=>p.name)));
    const invoked=[...block.matchAll(/(part\d+)_step c/g)].map(m=>m[1]);
    check("every piece used once "+pp,eq(invoked,parsed.map(p=>p.name)));
   }
   const agg=files[sp.base+"To"+sp.end+"Support.lean.txt"];
   check("aggregate alias exact "+pp,agg.includes("theorem "+sp.key+"Step"+st.phase+" : "+typename+" :=\n  "+sp.base+"Step"+st.phase+"."+sp.key+"Step"+st.phase));
   parts.push({cover:sp.key,phase:st.phase,path:pp,source_count:st.states.length,part_count:parsed.length,parts:parsed.map((p,i)=>({name:p.name,start:i*8,count:p.rows.length,rows_pin:H.pin(JSON.stringify(p.rows)+"\n")})),exact_full_union:true});
  }
 }
 const bsrc=files["Terminal36TwelfthOneTwoSixBranches.lean.txt"],shared36=shared.stages[0].states;
 for(const[digit,label]of[[1,"One"],[2,"Two"],[6,"Six"]]){
  const map=shared.phase36_membership_maps.find(x=>x.digit===digit),expected=map.indices.map(i=>shared36[i]);
  const def=bsrc.match(new RegExp("^def branch"+label+"36 : List \\(List Nat\\) := (.+)$","m"));check("branch literal exists "+digit,!!def);
  const actual=JSON.parse(def[1]),parsed=[...bsrc.matchAll(new RegExp("^private def (branch"+label+"Part\\d+) : List \\(List Nat\\) := (.+)$","gm"))].map(m=>({name:m[1],rows:JSON.parse(m[2])}));
  check("exact ordered shared membership map "+digit,eq(actual,expected));
  check("complete branch partition "+digit,eq(parsed.flatMap(p=>p.rows),expected));
  check("bounded branch parts "+digit,parsed.every(p=>p.rows.length>0&&p.rows.length<=8));
  for(const p of parsed)check("exact branch containment kernel "+p.name,bsrc.includes("private theorem "+p.name+"_contains :\n    "+p.name+".all (fun q => contains q sharedTree36)=true := by\n  decide +kernel"));
  check("branch soundness API "+digit,bsrc.includes("theorem branch"+label+"IntoShared (q : List Nat) (hq : q∈branch"+label+"36) : q∈sharedAt36 := by"));
  if(digit===6)check("same z6 phase36 list",eq(actual,data.third_cover.stages.find(s=>s.phase===36).states));
  includes.push({digit,name:"branch"+label+"36",count:actual.length,indices:map.indices,exact_rows:H.pin(JSON.stringify(actual)+"\n"),parts:parsed.length});
 }
 const allIndex=new Set(shared.phase36_membership_maps.flatMap(x=>x.indices));
 check("all shared36 rows have original branch origin",allIndex.size===shared36.length&&[...allIndex].every(i=>i>=0&&i<shared36.length));
 const seed=files["Terminal21TwelfthSixSeedSupport.lean.txt"];
 const good=JSON.parse(seed.match(/^def goodLong : List \(List Nat\) := (.+)$/m)[1]);
 check("goodLong nine exact",eq(good,data.good_long)&&good.length===9);
 check("short seed complement exact",eq(data.first_cover.stages[0].states,data.short_choices.filter(w=>!data.good_short.includes(w)).map(w=>data.core21.concat(w))));
 const goodKeys=new Set(good.map(q=>q.join(",")));
 check("second seed complement exact",eq(data.second_cover.stages[0].states,data.long_seeds.filter(q=>!goodKeys.has(q.join(",")))));
 check("third seed cartesian extension exact",eq(data.third_cover.stages[0].states,good.flatMap(q=>Array.from({length:19},(_,r)=>q.concat(r)))));
 const finalText=files["Terminal20TwelfthOneTwoSixBoundary.lean.txt"],finalRows=JSON.parse(finalText.match(/^def at53 : List \(List Nat\) := (.+)$/m)[1]);
 check("shared final18 equals boundary",eq(finalRows,shared.stages.at(-1).states)&&finalRows.length===18);
 check("first and second endpoints empty",data.first_cover.stages.at(-1).states.length===0&&data.second_cover.stages.at(-1).states.length===0);
 for(const[path,text]of Object.entries(files)){
  const pin=H.pin(text),row=index.files.find(x=>x.path===path);
  check("frozen source pin "+path,eq(pin,{git_blob:row.git_blob,bytes:row.bytes,sha256:row.sha256}));
  check("no proof escapes "+path,!/\b(sorry|admit|native_decide|unsafe)\b|^axiom\s/m.test(text));
  check("async disabled "+path,text.includes("set_option Elab.async false"));
  decls(path,text);
 }
 const guardLines=Object.values(files).flatMap(t=>t.split("\n").filter(l=>/^\s*change /.test(l)&&l.includes("&&")));
 check("all79 complete Bool guard parentheses",guardLines.length===79&&guardLines.every(l=>/^\s*change \(.+\)=true$/.test(l)));
 return{schema:"p196-z6-shared-textual-source-audit-v1",status:"PASS_TEXTUAL_AUTHOR_CHECKS_ONLY_UNCOMPILED",checks,trees,partitions:parts,branch_inclusions:includes,declarations,counts:{files:Object.keys(files).length,checks:checks.length,trees:trees.length,rows:trees.reduce((n,x)=>n+x.rows,0),phases:parts.length,kernel_parts:parts.reduce((n,x)=>n+x.part_count,0),declarations:declarations.length,public_theorems:declarations.filter(d=>d.kind==="theorem"&&d.visibility==="public").length,prints:Object.values(files).reduce((n,t)=>n+[...t.matchAll(/^#print axioms /gm)].length,0),branch_members:includes.reduce((n,x)=>n+x.count,0)},execution:{Lean_invocations:0,transition_evaluations:0,model_evaluations:0,census_replays:0}};
}
