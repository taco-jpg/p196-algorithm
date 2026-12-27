
function reviewResidual(inputs,H) {
 const checks=[],check=(name,condition,details)=>{checks.push({name,pass:!!condition,...(details===undefined?{}:{details})});if(!condition)throw Error(name);};
 const {source,index,api,observation,references}=inputs;
 const texts=new Map([[source.pin.git_blob,source.text],...references.map(r=>[r.pin.git_blob,r.text])]);
 check("whole current source identity",H.pin(source.text).git_blob===index.value.pin.git_blob);
 check("exact own declarations",api.value.own.length===11);
 check("exact imported declarations",api.value.called.length===6);
 check("no source proof placeholders",!/\b(sorry|admit|native_decide|axiom)\b/.test(source.text.replace(/^#print axioms.*$/gm,"")));
 const imports=[...source.text.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 check("exact three direct imports",JSON.stringify(imports)===JSON.stringify(index.value.imports.map(r=>r.module)));
 const printNames=[...source.text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 check("all nine printed theorem endpoints",JSON.stringify(printNames)===JSON.stringify(index.value.axiom_prints));
 const ownNames=[...source.text.matchAll(/^(?:def|theorem) ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
 check("complete eleven source declarations",JSON.stringify(ownNames)===JSON.stringify(index.value.declarations));
 for(const d of [...api.value.own,...api.value.called]){
  const actual=texts.get(d.source.git_blob);check("source present "+d.qualified_name,typeof actual==="string");
  const bytes=H.utf8(actual),full=H.utf8(d.full);
  check("exact full UTF8 interval "+d.qualified_name,full.length===d.end_byte-d.start_byte&&full.every((b,i)=>b===bytes[d.start_byte+i]));
  check("type separator body "+d.qualified_name,d.type+d.separator+d.body===d.full);
  for(const key of ["full","type","body"]){const p=H.pin(d[key]),v=d[key+"_pin"];check("exact "+key+" pin "+d.qualified_name,(!Object.hasOwn(v,"git_blob")||p.git_blob===v.git_blob)&&p.bytes===v.bytes&&p.sha256===v.sha256);}
 }
 const own=new Map(api.value.own.map(r=>[r.name,r])),called=new Map(api.value.called.map(r=>[r.name,r]));
 const heads=JSON.parse(own.get("residualHeads").body.trim());
 check("six distinct thirteen-entry heads",heads.length===6&&new Set(heads.map(JSON.stringify)).size===6&&heads.every(r=>r.length===13));
 check("accept exactly take13 membership",own.get("residualHeadAccept").body.trim()==="decide (q.take 13 ∈ residualHeads)");
 function parseTree(text){
  const tokens=text.match(/\.node|\.empty|\d+|[()[\],]/g)||[];
  check("tree token grammar",tokens.join("")===text.replace(/\s/g,""));
  let i=0;
  const take=t=>{if(tokens[i++]!==t)throw Error("tree token "+t);};
  function go(){
   if(tokens[i]===".empty"){i++;return [];}
   take("(");take(".node");const left=go();take("[");const row=[];
   while(tokens[i]!=="]"){const n=tokens[i++];if(!/^\d+$/.test(n))throw Error("natural literal");row.push(Number(n));if(tokens[i]!=="]")take(",");}
   take("]");const right=go();take(")");return [...left,row,...right];
  }
  const rows=go();check("tree fully consumed",i===tokens.length);return rows;
 }
 const parsed=[];
 for(let n=1;n<=3;n++){
  const d=called.get("residualTree"+n),rowdef=called.get("residualRows"+n),rows=parseTree(d.body);
  check("exact rows alias "+n,rowdef.body.trim()==="members residualTree"+n);
  check("case row count "+n,rows.length===[1370,704,666][n-1]);
  check("unique case literals "+n,new Set(rows.map(JSON.stringify)).size===rows.length);
  const projected=new Set();
  for(let j=0;j<rows.length;j++){
   const q=rows[j],h=q.slice(0,13);projected.add(JSON.stringify(h));
   check("case "+n+" literal "+j+" exact depth and digit bounds",q.length===15&&q.every(x=>Number.isInteger(x)&&x>=0&&x<=18));
   check("case "+n+" literal "+j+" six-head inclusion",heads.some(p=>JSON.stringify(p)===JSON.stringify(h)));
  }
  const observed=observation.value.cases[n-1];
  check("observed projection equality "+n,JSON.stringify([...projected].sort())===JSON.stringify(observed.heads.map(JSON.stringify).sort()));
  const encodings=[JSON.stringify(rows),JSON.stringify(rows)+"\n"];
  const matching=encodings.find(t=>H.pin(t).bytes===observed.row_pin.bytes&&H.pin(t).sha256===observed.row_pin.sha256);
  check("observed complete row pin "+n,typeof matching==="string");
  parsed.push({case:n,source:d.source,rows,unique_heads:[...projected].map(JSON.parse),row_encoding:matching.endsWith("\n")?"compact JSON with newline":"compact JSON without newline",pin:H.pin(matching)});
  check("closed finite kernel term "+n,/decide \+kernel/.test(own.get("residual"+n+"_all_heads").body));
  check("exact all_eq_true instantiation "+n,own.get("residual"+n+"_project").body.includes("List.all_eq_true.mp residual"+n+"_all_heads q hq"));
 }
 check("total residual literals",parsed.reduce((a,x)=>a+x.rows.length,0)===2740);
 check("same-row take15 to take13",own.get("same_row_residual_heads").full.includes("residual_project ((rows.getD (b+22) []).take 15) hres")&&own.get("same_row_residual_heads").full.includes("simpa only [List.take_take] using projected"));
 check("six exclusions remain explicit",own.get("same_row_residual_impossible").type.includes("hexcluded : ∀ p ∈ residualHeads, (rows.getD (b+22) []).take 13 ≠ p"));
 check("False uses actual head membership and equality",own.get("same_row_residual_impossible").body.includes("same_row_residual_heads rows b hres")&&own.get("same_row_residual_impossible").body.includes("exact hexcluded _ hhead rfl"));
 check("no memo-derived Lean premise",!/\b(visited|prior_dead|oneBase|FREE65|live_mask)\b/.test(source.text));
 const memo=observation.value.original_negative_records.map(r=>({...r,listed_visited_bit:(r.visited>>>r.tested_bit)&1,listed_live_bit:(r.live>>>r.tested_bit)&1}));
 for(let i=0;i<memo.length;i++)check("listed auxiliary mask bit "+i,memo[i].listed_visited_bit===1&&memo[i].listed_live_bit===0&&memo[i].prior_dead===0);
 return {schema:"p196-residual-six-head-independent-comparison-v1",status:"SOURCE_MATH_API_AND_LITERAL_COMPARISONS_PASS_NOT_INVOKED",
  checks_count:checks.length,all_pass:checks.every(x=>x.pass),checks,
  source:source.pin,source_index:index.pin,author_api:api.pin,observation:observation.pin,
  complete_own_declarations:api.value.own,complete_called_declarations:api.value.called,
  exact_reference_sources:references.map(r=>({module:r.module,pin:r.pin})),literal_cases:parsed,heads,
  auxiliary_memo_records:memo,auxiliary_memo_qualification:"The six listed mask fields were checked for internal bit consistency only; the original d5e9 source data were not re-acquired or replayed in this narrow peer. No Lean conclusion uses those fields.",
  standard_library_contracts:[
   {name:"List.all_eq_true",use:"Extract the Boolean predicate at the same listed q from a complete all=true theorem."},
   {name:"of_decide_eq_true",use:"Recover q.take13 membership through reducible residualHeadAccept."},
   {name:"List.take_take",use:"Take13 of take15 equals take13 for every List, without a width premise; the closed minimum reduces definitionally."}],
  native_status:"NOT_INVOKED",actions:{host_calls:0,Lean_calls:0,transition_calls:0,feasibility_queries:0,initial_image_enumerations:0,literal_projection_only:true},
  qualification:"The result projects the existing residual alternatives to six explicit heads. It does not exclude those heads, establish a cap contradiction without hexcluded, or adopt a saved negative bit as a proof."};
}
