function observeFToGSource(I,U){
 const obs=[],get=k=>I.pool[I.roles[k]].body,norm=s=>s.replace(/\s+/g,"");
 const req=(v,m)=>{if(!v)throw Error(m);};
 const group=(id,topic,fn)=>{try{fn();obs.push({id,topic,pass:true});}catch(e){obs.push({id,topic,pass:false,error:String(e.message||e)});}};
 function dec(s,marker){
   const p=s.indexOf(marker);req(p>=0,"missing "+marker);const b=s.indexOf(":=",p);req(b>=0,"missing proof");
   const x=s.slice(p+marker.length,b).trim();let d=0,j=-1;
   for(let i=0;i<x.length;i++){if("([{".includes(x[i]))d++;else if(")]}".includes(x[i]))d--;else if(x[i]===":"&&d===0){j=i;break;}}
   req(j>=0,"missing type colon");return{header:x.slice(0,j).trim(),result:x.slice(j+1).trim(),proof:s.slice(b)};
 }
 const s=get("source"),a=get("audit"),M=JSON.parse(get("map")),C=JSON.parse(get("construction")),V=JSON.parse(get("inverse"));
 const pub=dec(s,"theorem "+I.expected.endpoint),aud=dec(a,"example");
 group("01","Whole selected and direct source custody",()=>{
   for(const [sha,v]of Object.entries(I.pool)){const r=U.rawIdentity(U.utf8Encode(v.body,33554432));U.assertIdentity(r,v.record,sha);req(r.computed_git_blob===sha,"pool identity");}
   req(I.whole_body_count===Object.keys(I.pool).length,"body count");
 });
 group("02","Minimal exact canonical imports and namespace availability",()=>{
   req(s.split("\n").filter(l=>l.startsWith("import ")).join("\n")==="import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","unexpected source import");
   req(get("canonical_provider").startsWith("import P196.Foundations.LychrelDigitSums\n"),"provider Foundation import");
   req(get("canonical_provider").includes("theorem canonical_columns_agree"),"canonical equality API");
   for(const x of[s,a])req(x.includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization"),"namespace opening");
 });
 group("03","Full12 exact caller and full imported type",()=>{
   req(norm(pub.header)===norm(I.expected.header)&&norm(pub.result)===norm(I.expected.result),"selected public contract");
   req(norm(aud.header)===norm(pub.header)&&norm(aud.result)===norm(pub.result),"full audit type");
   req(M.arity===12&&M.ordered_inputs.join(",")==="n,t,hn,ht,g,f,K,M,hg,hf,hM,hWord","ordered caller");
   req(pub.header.includes("(ht : 1 ≤ t)")&&pub.header.includes("(hM : 5 ≤ M)"),"age/width caller");
 });
 group("04","Seven exact private donor declarations",()=>{
   req(C.copied_declarations.length===7,"copy count");
   for(const d of C.copied_declarations){req(s.includes(d.body),"selected literal copy "+d.name);const donor=I.pool[d.source.computed_git_blob];req(!!donor&&donor.body.includes(d.body),"whole donor copy "+d.name);}
 });
 group("05","Explicit quotient and reflected-bit inlets",()=>{
   for(const i of[1,2,3,4,5])req(s.includes("backCarry_bounded q N "+i+" hq.2.2.1"),"reflected bound "+i);
   req(s.includes("carry_bounded q N hq.2.2.1 N (Nat.le_refl N)"),"terminal bit bound");
   for(const name of["f_twelve_outer","f_second_phase","f_fifth_low_zero","f_fifth_low_one","f_fifth_back_one"]){const d=dec(s,"private theorem "+name);req(d.header.includes("(hb : b ≤ 1)"),"missing reflected bit "+name);req(d.header.includes("(hc : c =")&&d.header.includes("(hr :"),"missing quotient "+name);}
   req(s.includes("fringe_third_phase (q 2) (carry q 3) (backCarry q N 2)"),"third phase actual operands");
 });
 group("06","Target symmetry, nongrowth and SAME canonical map",()=>{
   const z=norm(s);
   for(const x of[
    "ha.2.2.2.1 0 (by decide : 0 < 5)",
    "ha.2.2.2.1 2 (by decide : 2 < 6)",
    "ha.2.2.2.1 2 (by decide : 2 < 7)",
    "canonical_next_map n (t - 1) g f K M hg hFNext",
    "f_twelve_nongrowing (columnSum g K) K hgA hOut0",
    "have hKM : K = M := by simpa only [nextWidth,hZero,if_pos] using hWidth",
    "have hK8 : 8 ≤ K := hKM.symm ▸ hM8",
    "f_prefix_ports (columnSum g K) K hgA hK5 hZero hOut0 hOut2 hOut3 hOutFamily"
   ])req(z.includes(norm(x)),"missing exact transport/domain inlet "+x);
   req(z.includes(norm("rw [hMap 1 hOneM,hMap 4 hFourM] at hPorts")),"same output substitution");
   req(z.includes(norm("exact ⟨hK8,hZero,hKM,hMap,hPorts⟩")),"complete assembly");
 });
 group("07","All eleven retained saved coefficient rows and correlated type groups",()=>{
   req(M.rows.length===11&&M.groups.join(",")==="4,5,2","eleven row grouping");
   const P=JSON.parse(get("saved_projection"));
   const saved=P.rows.flatMap(x=>x.row.predecessors.map(g=>JSON.stringify({F1:x.word[1],F4:x.word[4],G:g}))).sort();
   const declared=M.rows.map(x=>JSON.stringify({F1:x.F1,F4:x.F4,G:x.G})).sort();
   req(JSON.stringify(saved)===JSON.stringify(declared),"saved coefficient row identity");
   req(M.rows.every(r=>r.low.length===5&&r.back.length===5),"listed port index coverage");
   req(norm(pub.result).includes(norm("(columnSum g K) 4 = 14 ∧ carry (columnSum g K) 5 = 1 ∧ backCarry (columnSum g K) K 5 = 1")),"G14 branch removed");
   req(norm(pub.result).includes(norm("(columnSum g K) 4 = 9 ∧ carry (columnSum g K) 5 = 1 ∧ backCarry (columnSum g K) K 5 = 0")),"seven-tail9 high phase removed");
 });
 group("08","Public solver-free proof and full audit application",()=>{
   req(!/\bomega\b/.test(pub.proof),"public omega");
   const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
   req(!/\b(?:sorry|admit|native_decide|unsafe)\b/.test(clean),"forbidden proof operation");
   req(!/^\s*(?:axiom|constant)\b/m.test(clean),"new axiom");
   req(norm(a).includes(norm(":= "+I.expected.endpoint+" n t hn ht g f K M hg hf hM hWord")),"audit arguments");
   req(a.includes("#print axioms "+I.expected.module+"."+I.expected.endpoint),"qualified axiom audit");
   req((clean.match(/^private theorem /gm)||[]).length===20,"private declaration count");
 });
 group("09","Exact creation inverse and unchanged first pair",()=>{
   const apply=(s,sp)=>{let out=s;for(const e of sp){req(out.slice(e.position,e.position+e.delete_text.length)===e.delete_text,"inverse deletion");out=out.slice(0,e.position)+e.insert_text+out.slice(e.position+e.delete_text.length);}return out;};
   req(V.counts.pairs===2&&V.counts.stages===2&&V.counts.positions===2&&V.counts.whole_bodies===3,"creation counts");
   for(const p of V.pairs){let cur=V.pool[p.initial].body;for(const st of p.stages){const next=apply(cur,st.forward);req(next===V.pool[st.after].body,"creation forward");req(apply(next,st.reverse)===cur,"creation reverse");cur=next;}req(cur===V.pool[p.final].body,"creation final");}
   const first=JSON.parse(get("first"));req(first.selected.source.computed_git_blob===I.roles.source&&first.selected.audit.computed_git_blob===I.roles.audit,"first pair changed");
 });
 group("10","Complete source history and no mathematical replay",()=>{
   const H=JSON.parse(get("history")),A=JSON.parse(get("manual"));
   req(H.source_corrections_after_first.length===0,"unreported selected correction");
   req(H.first_comparison_invocations===0&&I.operations_before_intent.source_comparison===0,"pre-intent comparison history");
   req(A.new_declarations.length===13&&A.counts.literal_copies===7&&A.counts.max_new_scalar_nat_values===4,"manual helper scope");
   req(A.topics.length===14,"manual topic scope");
   for(const k of["lean","native","inverse_relation","rank","finite_search","ancestor_checker"])req(H.operations[k]===0,"forbidden replay "+k);
 });
 return{schema:"p196.f-to-g-author-observations.v1",status:obs.every(x=>x.pass)?"PASS_SOURCE_API_ONLY":"SOURCE_OBSERVATION_FAILURES",observations:obs,summary:{total:obs.length,passed:obs.filter(x=>x.pass).length,failed:obs.filter(x=>!x.pass).length},operations:{new_static_comparison:1,lean:0,native:0,prefix_inverse:0,rank:0,finite_search:0,ancestor_replay:0},qualification:"Source/custody comparisons only. Comparing the already-saved11 row strings does not invoke the prefix inverse or any rank computation."};
}
