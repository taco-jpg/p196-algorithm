function observeHFiveSource(I,U){
 const out=[],get=k=>I.pool[I.roles[k]].body,parse=k=>JSON.parse(get(k)),norm=s=>s.replace(/\s+/g,""),word=w=>JSON.stringify(w);
 const require=(v,m)=>{if(!v)throw Error(m);},group=(id,topic,fn)=>{try{fn();out.push({id,topic,pass:true});}catch(e){out.push({id,topic,pass:false,error:String(e.message||e)});}};
 const s=get("source"),a=get("audit"),P=parse("closure"),F=parse("f16_projection"),M=parse("map");
 const decl=(text,name)=>{const m=new RegExp("^(?:private )?theorem "+name+"\\b","m").exec(text);require(!!m,"missing theorem "+name);const tail=text.slice(m.index+m[0].length),n=tail.search(/\n(?:private theorem|theorem|def|#print|end)\b/);return text.slice(m.index,n<0?text.length:m.index+m[0].length+n).trim();};
 const contract=(text,marker)=>{const p=text.indexOf(marker),b=text.indexOf(":=",p);require(p>=0&&b>p,"declaration delimiters");const x=text.slice(p+marker.length,b).trim();let d=0,j=-1;for(let i=0;i<x.length;i++){if("([{".includes(x[i]))d++;else if(")]}".includes(x[i]))d--;else if(x[i]===":"&&d===0){j=i;break;}}require(j>=0,"type delimiter");return{header:x.slice(0,j).trim(),result:x.slice(j+1).trim(),proof:text.slice(b)};};
 const old=new Map(F.nodes.map(n=>[word(n.word),n])),saved=new Map(P.nodes.map(n=>[word(n.word),n])),fresh=P.nodes.filter(n=>!old.has(word(n.word))),union=new Map([...old,...fresh.map(n=>[word(n.word),n])]);
 group("01","Exact selected and complete direct-source custody",()=>{
  for(const[sha,v]of Object.entries(I.pool)){const r=U.rawIdentity(U.utf8Encode(v.body,33554432));U.assertIdentity(r,v.record,sha);require(r.computed_git_blob===sha,"pool key");}
  require(I.whole_body_count===Object.keys(I.pool).length,"whole body count");
  const first=parse("first");require(first.source_body===s&&first.audit_body===a,"first pair changed");
  require(first.selected.source.computed_git_blob===I.roles.source&&first.selected.audit.computed_git_blob===I.roles.audit,"first selection");
  require(P.source.computed_git_blob==="acdf41c521d35a9915bd6fd1cbf74cb6f2fee4ff","saved4096 binding");
 });
 group("02","Literal saved rank union and lookup-tree encoding",()=>{
  require(P.nodes.length===115&&P.nodes.reduce((v,n)=>v+n.row.predecessors.length,0)===116,"closure size");
  require(old.size===134&&fresh.length===78&&union.size===212,"saved union sizes");
  require(P.nodes.filter(n=>old.has(word(n.word))).length===37,"overlap size");
  for(const n of P.nodes)if(old.has(word(n.word)))require(old.get(word(n.word)).rank===n.rank,"inherited saved rank");
  const entries=[...s.matchAll(/\(RankTree\.node (\d+) (\[[\d,]+\]) (\d+)/g)].map(m=>({key:Number(m[1]),word:JSON.parse(m[2]),rank:Number(m[3])}));
  require(entries.length===212&&new Set(entries.map(n=>word(n.word))).size===212,"tree node set");
  for(const n of entries){const r=union.get(word(n.word));require(!!r&&r.rank===n.rank,"literal node/rank");require(n.key===n.word.reduce((v,d)=>19*v+d,1),"existing wordCode encoding");}
  require(norm(s).includes(norm("def finiteHRoots : List Word := "+I.expected.root_list)),"root family");
  require(JSON.stringify(P.roots)===JSON.stringify(I.expected.root_lookups),"root ranks");
 });
 group("03","Inherited134 row and width proofs without old enumeration",()=>{
  require(s.includes(I.expected.inheritance_helpers)&&get("inheritance_donor").includes(I.expected.inheritance_helpers),"literal inherited helpers");
  require(s.includes(I.expected.complete_enumeration_proof)&&get("inheritance_donor").includes(I.expected.complete_enumeration_proof),"literal original-relation bridge");
  const rows=decl(s,"checked_fast_rows"),widths=decl(s,"checked_widths");
  require((rows.match(/\(inherited_row /g)||[]).length===134,"inherited row calls");
  require((widths.match(/\(inherited_width /g)||[]).length===134,"inherited width calls");
  for(const n of F.nodes){
   require(rows.includes("(inherited_row "+word(n.word)+" "+n.rank+" (by decide +kernel))"),"old row lookup transport");
   require(widths.includes("(inherited_width "+word(n.word)+" "+n.rank+" (by decide +kernel))"),"old width lookup transport");
  }
  const N=parse("f16_native_result");require(N.status==="THREEPASS_EXACT_SELECTED_TARGET"&&N.module==="P196.Direct196Nongrowth.FSixteenHighTailRankCertificate","existing native receipt");
  require(N.selected.source.git_blob===I.roles.f16_source&&N.selected.audit.git_blob===I.roles.f16_audit,"exact native imported bytes");
  require(get("prefix_certificate").includes("theorem checkedRows_closed")&&get("prefix_certificate").includes("theorem lookup_all"),"existing transport APIs");
 });
 group("04","Exactly78 new unexecuted complete-fast-row leaf statements",()=>{
  const matches=[...s.matchAll(/^private theorem (new_fast_row_\d{3}) :\n    checkRow rankTree SevenColumn\.fastPrefixPredecessors (\[[\d,]+\]) (\d+) = true := by\n  decide \+kernel$/gm)];
  require(matches.length===78,"new leaf count");
  const found=new Set(),rows=decl(s,"checked_fast_rows");
  for(const m of matches){const w=JSON.parse(m[2]),k=word(w),r=Number(m[3]);require(!old.has(k),"inherited row re-evaluated");require(saved.has(k)&&saved.get(k).rank===r,"saved new rank");require(!found.has(k),"duplicate new leaf");found.add(k);require((rows.match(new RegExp("\\b"+m[1]+"\\b","g"))||[]).length===1,"leaf assembly occurrence");}
  require(found.size===fresh.length&&fresh.every(n=>found.has(word(n.word))),"all and only new leaves");
  require(norm(decl(s,"checked_rows")).includes(norm("(SevenColumn.fastPrefixPredecessors_mem_iff (p := p) (s := q)).mpr h")),"completeness direction");
  require(I.operations.kernel_row_evaluation===0&&I.operations.inverse_evaluation===0&&I.operations.rank_propagation===0,"unexecuted leaf qualification");
 });
 group("05","Six complete imported theorem types and ordered full8 audit",()=>{
  const names=I.expected.public_names,types=[
   "CheckedRows rankTree SevenColumn.fastPrefixPredecessors",
   "CheckedRows rankTree SevenColumn.prefixPredecessors",I.expected.width_type,
   "finiteHRoots.all (checkInitial rankTree 7) = true",I.expected.lookup_type,I.expected.numeric_result];
  const ex=[...a.matchAll(/^example\b/gm)];require(ex.length===6,"audit count");
  for(let i=0;i<names.length;i++){const d=contract(decl(s,names[i]),"theorem "+names[i]),end=i+1<ex.length?ex[i+1].index:a.indexOf("#print",ex[i].index),au=contract(a.slice(ex[i].index,end),"example");
   require(norm(d.result)===norm(types[i]),"public result "+names[i]);require(norm(d.header)===norm(i===5?I.expected.numeric_header:""),"public header "+names[i]);
   require(norm(au.result)===norm(d.result)&&norm(au.header)===norm(d.header),"full audit "+names[i]);
   require(a.includes("#print axioms "+I.expected.module+"."+names[i]),"axiom query "+names[i]);
  }
  require(norm(a).includes(norm("numeric_after_eight_no_five_h_roots n t hn ht d L hd hL")),"full8 operands");
  require(s.startsWith("import P196.Direct196Nongrowth.FSixteenHighTailRankCertificate\n")&&(s.match(/^import /gm)||[]).length===1,"minimal direct import");
 });
 group("06","Actual age, width API and exact root bound",()=>{
  const z=norm(s);
  for(const text of[
   "private theorem rank_age_conflict (t r : Nat) (ht : 8 ≤ t) (hr : r ≤ 7) (htr : t ≤ r) : False := by omega",
   "have hc := (List.all_eq_true.mp checked_initials) (wordPrefix (columnSum d L) 5) hbad",
   "obtain ⟨r,hr,hr7⟩ := checkInitial_sound hc",
   "P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_time_le_rank rankTree checked_rows checked_widths n hn t d L r hd hL hr",
   "exact rank_age_conflict t r ht hr7 htime"
  ])require(z.includes(norm(text)),"age or width inlet "+text);
  require(get("age_provider").includes("theorem numeric_time_le_rank (tree : RankTree)")&&get("age_provider").includes("def shortWidthConflict (w : Word)"),"existing age and width API");
  require(!/\bomega\b/.test(contract(decl(s,I.expected.endpoint),"theorem "+I.expected.endpoint).proof),"public solver");
  const c=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");require(!/\b(?:sorry|admit|native_decide|unsafe|by_contra)\b/.test(c),"unsupported proof token");
  require((c.match(/^private theorem /gm)||[]).length===82&&(c.match(/^theorem /gm)||[]).length===6,"declaration counts");
 });
 group("07","Reversible text construction and complete preserved history",()=>{
  const V=parse("inverse");require(V.counts.pairs===2&&V.counts.stages===2&&V.counts.positions===2&&V.counts.whole_bodies===3,"inverse counts");
  const apply=(text,spans)=>{let r=text;for(const e of spans){require(r.slice(e.position,e.position+e.delete_text.length)===e.delete_text,"text deletion");r=r.slice(0,e.position)+e.insert_text+r.slice(e.position+e.delete_text.length);}return r;};
  for(const p of V.pairs){let t=V.pool[p.initial].body;for(const st of p.stages){const next=apply(t,st.forward);require(next===V.pool[st.after].body&&apply(next,st.reverse)===t,"text creation directions");t=next;}require(t===V.pool[p.final].body,"creation final");}
  const H=parse("history"),C=parse("construction");require(H.selected_changes_after_first.length===0&&H.author_comparisons_before_intent===0,"history");require(C.construction_invocations===1&&C.operations.rank_propagation===0&&C.operations.inverse_evaluation===0,"construction limits");
  require(parse("manual").topics.length===12,"manual topic binding");
  require(I.history.source_comparisons_before_intent===0&&I.operations.native===0&&I.operations.ancestor_replay===0,"prior operations");
 });
 return{schema:"p196.h-five-source-observations.v1",status:out.every(x=>x.pass)?"PASS_SOURCE_CONTRACT_ONLY_UNCOMPILED":"SOURCE_OBSERVATION_FAILURES",observations:out,summary:{total:out.length,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length},selected:{source:I.expected.source,audit:I.expected.audit},operations:{new_static_source_comparison:1,rank_propagation:0,inverse_evaluation:0,kernel_row_evaluation:0,lean:0,native:0,ancestor_replay:0},qualification:"Saved-data/source/interface and text-inverse observations only. No predecessor relation or rank certificate is evaluated; all78 new kernel row proofs remain pending."};
}