function auditOneTwoSourceSet(files,data,shared,index,label,H) {
 const checks=[],trees=[],partitions=[],declarations=[],scalar_records=[],suffix_aliases=[];
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(name);};
 function parseTree(text){
  const tokens=text.match(/\.empty|\.node|[()[\],]|\d+/g)||[];let at=0;
  function take(x){if(tokens[at++]!==x)throw Error("tree token "+x);}
  function row(){take("[");const q=[];while(tokens[at]!=="]"){const v=Number(tokens[at++]);if(!Number.isInteger(v))throw Error("tree integer");q.push(v);if(tokens[at]===",")at++;else if(tokens[at]!=="]")throw Error("tree row delimiter");}take("]");return q;}
  function node(){if(tokens[at]===".empty"){at++;return {rows:[],height:0};}take("(");take(".node");const l=node(),q=row(),r=node();take(")");if(Math.abs(l.rows.length-r.rows.length)>1)throw Error("unbalanced literal tree");return {rows:l.rows.concat([q],r.rows),height:1+Math.max(l.height,r.height)};}
  const out=node();if(at!==tokens.length)throw Error("tree trailing content");return out;
 }
 function recordDeclarations(path,text){
  const matches=[...text.matchAll(/^(private\s+)?(def|theorem)\s+([A-Za-z0-9_']+)/gm)],namespace=text.match(/^namespace (.+)$/m)?.[1];
  for(let i=0;i<matches.length;i++){
   const m=matches[i];let block=text.slice(m.index,i+1<matches.length?matches[i+1].index:text.length);
   const stop=block.search(/^#print|^end /m);if(stop>=0)block=block.slice(0,stop);block=block.replace(/\n+$/,"\n");
   const delim=m[2]==="def"?block.indexOf(":="):(block.match(/:=\s*by\b/)?.index??block.indexOf(":="));
   check("complete declaration delimiter "+path+":"+m[3],delim>=0);
   declarations.push({path,module:"P196.W20ScalarT240."+path.replace(/\.lean\.txt$/,""),namespace,name:m[3],kind:m[2],visibility:m[1]?"private":"public",complete:H.pin(block),type:H.pin(block.slice(0,delim)),body:H.pin(block.slice(delim)),full_type:block.slice(0,delim)});
  }
 }
 const prefix="Terminal21Twelfth"+label;
 const specs=[
  {key:"short",base:prefix+"Short",at:"s",guard:"shortGuard",initial:12,end:36,stages:data.first_cover.stages},
  {key:"long",base:prefix+"Long",at:"l",guard:"lateGuard",initial:13,end:53,stages:data.second_cover.stages},
  {key:"third",base:prefix+"Third",at:"t",guard:"lateGuard",initial:14,end:36,stages:data.third_cover.stages}
 ];
 for(const spec of specs){
  check("phase interval "+spec.key,equal(spec.stages.map(s=>s.phase),Array.from({length:spec.end-20},(_,i)=>21+i)));
  for(let n=0;n<spec.stages.length;n++){
   const st=spec.stages[n],path=spec.base+"Tree"+st.phase+".lean.txt",text=files[path],m=text.match(/^def (\w+) : PrefixTree := (.+)$/m);
   check("tree definition "+path,!!m);
   const parsed=parseTree(m[2]),depth=spec.initial-(Math.floor((st.phase-1)/4)-5),rows=parsed.rows;
   check("exact complete saved rows "+path,equal(rows,st.states),{count:rows.length});
   check("source crop length "+path,rows.every(q=>q.length===depth),{depth});
   check("coefficient bounds "+path,rows.every(q=>q.every(v=>Number.isInteger(v)&&v>=0&&v<=18)));
   check("unique saved rows "+path,new Set(rows.map(q=>q.join(","))).size===rows.length);
   check("fixed-width lexical order "+path,rows.every((q,i)=>{if(!i)return true;const p=rows[i-1];for(let j=0;j<q.length;j++)if(p[j]!==q[j])return p[j]<q[j];return false;}));
   check("members alias "+path,text.includes("def "+spec.at+"At"+st.phase+" : List (List Nat) := members "+spec.at+"Tree"+st.phase));
   if(n){const prev=spec.stages[n-1],seen=new Map();let valid=true;for(const e of st.edges){if(!Array.isArray(e)||e.length!==3||!e.every(Number.isInteger)||e[0]<0||e[0]>=prev.states.length||e[1]<0||e[1]>1||e[2]<0||e[2]>=rows.length)valid=false;const key=e[0]+","+e[1];if(seen.has(key)&&seen.get(key)!==e[2])valid=false;seen.set(key,e[2]);}
    check("saved edge indices and functional output "+path,valid,{edges:st.edges.length,transition_evaluation:false});}
   trees.push({cover:spec.key,phase:st.phase,path,depth,count:rows.length,height:parsed.height,source:index.files.find(f=>f.path===path),saved_rows:H.pin(JSON.stringify(st.states)+"\n"),parsed_rows:H.pin(JSON.stringify(rows)+"\n")});
   if(st.phase===spec.end)continue;
   const stepPath=spec.base+"Step"+st.phase+".lean.txt",s=files[stepPath];
   const pieces=[...s.matchAll(/^private def (part\d+) : List \(List Nat\) := (.+)$/gm)].map(x=>({name:x[1],rows:JSON.parse(x[2])}));
   check("full saved partition "+stepPath,equal(pieces.flatMap(x=>x.rows),st.states));
   check("eight-row pieces "+stepPath,pieces.length===Math.ceil(st.states.length/8)&&pieces.every(x=>x.rows.length>0&&x.rows.length<=8));
   check("adjacent tree imports only "+stepPath,equal([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.W20ScalarT240."+spec.base+"Tree"+st.phase,"P196.W20ScalarT240."+spec.base+"Tree"+(st.phase+1)]));
   const claim="treeStepClaim "+st.phase+" "+spec.at+"At"+st.phase+" "+spec.at+"Tree"+(st.phase+1)+" ("+spec.guard+" "+(st.phase+1)+")";
   for(const p of pieces)check("complete kernel statement and body "+stepPath+":"+p.name,s.includes("private theorem "+p.name+"_step :\n    treeStepClaim "+st.phase+" "+p.name+" "+spec.at+"Tree"+(st.phase+1)+" ("+spec.guard+" "+(st.phase+1)+") := by\n  unfold treeStepClaim\n  decide +kernel"));
   check("aggregate type "+stepPath,s.includes("theorem "+spec.key+"Step"+st.phase+" : "+claim+" := by"));
   if(pieces.length===1)check("single-piece exact aggregate "+stepPath,s.includes("  exact "+pieces[0].name+"_step\n"));
   else {
    const block=s.slice(s.indexOf("  have partition :")),pre=block.slice(0,block.indexOf(" := by rfl"));
    check("partition definition names "+stepPath,equal(pre.match(/part\d+/g),pieces.map(x=>x.name)));
    check("every kernel used exactly once "+stepPath,equal([...block.matchAll(/(part\d+)_step c/g)].map(x=>x[1]),pieces.map(x=>x.name)));
    check("aggregate Boolean normalization "+stepPath,block.includes("  rw [partition]\n  intro c\n  simp only [List.all_append, Bool.and_eq_true]\n"));
   }
   const aggregate=files[spec.base+"To"+spec.end+"Support.lean.txt"];
   check("complete public stage alias "+stepPath,aggregate.includes("theorem "+spec.key+"Step"+st.phase+" : "+claim+" :=\n  "+spec.base+"Step"+st.phase+"."+spec.key+"Step"+st.phase));
   partitions.push({cover:spec.key,phase:st.phase,path,source_count:st.states.length,parts:pieces.map((p,i)=>({name:p.name,start:8*i,count:p.rows.length,pin:H.pin(JSON.stringify(p.rows)+"\n")}))});
  }
 }
 const supportPath="Terminal20TwelveTwelfth"+label+"Support.lean.txt",support=files[supportPath],seed=files[prefix+"SeedSupport.lean.txt"];
 function literal(text,name){const m=text.match(new RegExp("^def "+name+"[^\\n]* := (.+)$","m"));if(!m)throw Error("missing literal "+name);return JSON.parse(m[1]);}
 check("support core21",equal(literal(support,"core21"),data.core21));
 check("support source20 digit",support.includes("def source20 (v : Nat) : List Nat := [12,15,9,3,3,14,2,16,15,15,9,"+data.digit+",v]"));
 check("support same source extension",support.includes("def source20Long (v w : Nat) : List Nat := source20 v ++ [w]"));
 for(const[name,key]of [["goodShort","good_short"],["sourceChoices","source_choices"],["longSeeds","long_seeds"]])check("support literal "+name,equal(literal(support,name),data[key]));
 const good=literal(seed,"goodLong");
 check("goodLong exact",equal(good,data.good_long));
 check("first complement seeds",equal(data.first_cover.stages[0].states,data.short_choices.filter(w=>!data.good_short.includes(w)).map(w=>data.core21.concat(w))));
 const goodSet=new Set(good.map(q=>q.join(",")));
 check("second complement seeds",equal(data.second_cover.stages[0].states,data.long_seeds.filter(q=>!goodSet.has(q.join(",")))));
 check("third same-row extension seeds",equal(data.third_cover.stages[0].states,good.flatMap(q=>Array.from({length:19},(_,r)=>q.concat(r)))));
 check("first and second terminal emptiness",data.first_cover.stages.at(-1).states.length===0&&data.second_cover.stages.at(-1).states.length===0);
 const shortKeys=data.short_scalar_cases.map(x=>x.v+","+x.c),expectedShort=Array.from({length:19},(_,v)=>[v+",0",v+",1"]).flat();
 check("all38 original short records",equal(shortKeys,expectedShort));
 check("short recorded target statements",data.short_scalar_cases.every(x=>equal(x.target.slice(0,11),data.core21)&&x.target.length===12&&data.short_choices.includes(x.target[11])));
 const choices=[...new Set(data.short_scalar_cases.filter(x=>data.good_short.includes(x.target[11])).map(x=>x.v))].sort((a,b)=>a-b);
 check("recorded short source choices",equal(choices,data.source_choices));
 const longKeys=data.long_scalar_cases.map(x=>x.v+","+x.w+","+x.c),expectedLong=data.source_choices.flatMap(v=>Array.from({length:19},(_,w)=>[v+","+w+",0",v+","+w+",1"]).flat());
 check("complete saved long record domain",equal(longKeys,expectedLong));
 const savedLong=[...new Map(data.long_scalar_cases.filter(x=>x.retained).map(x=>[x.target.join(","),x.target])).values()].sort((a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;});
 check("recorded long image equals literal seeds",equal(savedLong,data.long_seeds));
 check("saved long retained predicate",data.long_scalar_cases.every(x=>x.target.length===13&&equal(x.target.slice(0,11),data.core21)&&x.retained===data.good_short.includes(x.target[11])));
 scalar_records.push({short_records:data.short_scalar_cases.length,long_records:data.long_scalar_cases.length,complete_domain:true,arithmetic_reevaluated:false});
 const map=shared.phase36_membership_maps.find(x=>x.digit===data.digit),shared36=shared.stages[0].states;
 check("exact branch entry into shared",equal(map.indices.map(i=>shared36[i]),data.third_cover.stages.at(-1).states));
 const eqSource=files[prefix+"ThirdToShared.lean.txt"];
 check("definitional bridge type and body",eqSource.includes("theorem third36_eq_branch"+label+" : tAt36=branch"+label+"36 := by\n  rfl"));
 const aliases=data.full_third_suffix_aliases.stages;
 check("all original suffix alias phases",equal(aliases.map(x=>x.phase),Array.from({length:18},(_,i)=>36+i)));
 let previous;
 for(const a of aliases){
  const st=shared.stages.find(s=>s.phase===a.phase),set=new Set(a.state_indices);
  check("suffix state alias bounds "+a.phase,set.size===a.state_indices.length&&a.state_indices.every(i=>Number.isInteger(i)&&i>=0&&i<st.states.length));
  if(a.phase===36)check("suffix entry alias exact",equal(a.state_indices,map.indices));
  else check("suffix edge alias source and target bounds "+a.phase,new Set(a.edge_indices).size===a.edge_indices.length&&a.edge_indices.every(i=>Number.isInteger(i)&&i>=0&&i<st.edges.length&&previous.has(st.edges[i][0])&&set.has(st.edges[i][2])));
  suffix_aliases.push({phase:a.phase,rows:a.state_indices.length,edges:a.edge_indices.length,source_alias:H.pin(JSON.stringify(a)+"\n"),rows_identity:H.pin(JSON.stringify(a.state_indices.map(i=>st.states[i]))+"\n")});previous=set;
 }
 check("retained late outcome row aliases",equal(data.full_late_computation.outcomes.map(x=>x.row),aliases.at(-1).state_indices.map(i=>shared.stages.at(-1).states[i])));
 for(const[path,text]of Object.entries(files)){
  const p=H.pin(text),row=index.files.find(f=>f.path===path);
  check("full frozen source pin "+path,!!row&&p.git_blob===row.git_blob&&p.bytes===row.bytes&&p.sha256===row.sha256);
  check("no proof escapes "+path,!/\b(sorry|admit|native_decide|unsafe)\b|^axiom\s/m.test(text));
  check("async and explicit variables "+path,text.includes("set_option Elab.async false")&&text.includes("set_option autoImplicit false"));
  recordDeclarations(path,text);
 }
 const actual=files["Terminal20TwelveTwelfth"+label+"Cut.lean.txt"],guardLines=actual.split("\n").filter(l=>/^\s*change /.test(l)&&l.includes("&&"));
 function entireParen(line){const s=line.trim().slice(7);if(s[0]!=="(")return false;let d=0;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;if(d===0)return s.slice(i+1).trim()==="=true";}return false;}
 check("all62 complete Boolean guard parentheses",guardLines.length===62&&guardLines.every(entireParen));
 const transports=[...actual.matchAll(/exact caps_tree_forward_mem width rows hc b hb (\d+) \(by decide\)\n\s+(\d+) \(by decide\) hw(\d+) ([slt])At(\d+) ([slt])Tree(\d+) \((shortGuard|lateGuard) (\d+)\)\n\s+reach(\d+) guard(\d+) (short|long|third)Step(\d+)/g)];
 check("all62 actual transport calls recorded",transports.length===62);
 for(const m of transports){const s=Number(m[1]),k=Number(m[2]),cover=m[12],spec=specs.find(x=>x.key===cover),depth=spec.initial-(Math.floor((s-1)/4)-5);check("same actual stage "+cover+s,k===depth&&m[2]===m[3]&&m[4]===spec.at&&m[6]===spec.at&&Number(m[5])===s&&Number(m[7])===s+1&&m[8]===spec.guard&&Number(m[9])===s+1&&Number(m[10])===s&&Number(m[11])===s+1&&Number(m[13])===s);}
 return {schema:"p196-one-two-independent-textual-audit-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",label,digit:data.digit,checks,trees,partitions,declarations,scalar_records,suffix_aliases,counts:{files:Object.keys(files).length,checks:checks.length,trees:trees.length,rows:trees.reduce((n,x)=>n+x.count,0),stages:partitions.length,pieces:partitions.reduce((n,x)=>n+x.parts.length,0),declarations:declarations.length,public_theorems:declarations.filter(x=>x.kind==="theorem"&&x.visibility==="public").length,prints:Object.values(files).reduce((n,t)=>n+[...t.matchAll(/^#print axioms /gm)].length,0),actual_transports:transports.length},execution:{Lean:0,model_evaluation:0,transition_evaluation:0,census:0}};
}
