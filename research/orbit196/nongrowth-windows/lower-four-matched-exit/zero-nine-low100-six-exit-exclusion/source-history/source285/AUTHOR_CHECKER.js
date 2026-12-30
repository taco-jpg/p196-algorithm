function checkCurrent(I){
 const R=(0,eval)(I.reader+"\nmakeTypeReader()");
 const H=(0,eval)(I.hashHelper+"\n({fingerprint})");
 const norm=R.normalizer(I.definitions),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const rows=I.retainedLiteralRows.map(x=>({...x,coverage:"retained current literal-generation comparison, not rerun"}));
 function add(name,pass,detail){rows.push({name,pass:!!pass,coverage:"fresh current comparison",...(detail===undefined?{}:{detail})});}
 add("retained literal source binding",eq(I.literalBinding.source,H.fingerprint(I.source)));
 add("retained literal audit binding",eq(I.literalBinding.audit,H.fingerprint(I.audit)));
 add("retained whole-parent comparison",I.literalBinding.whole_parent===true);
 for(const pair of I.endpointPairs){
   const p=R.declaration(I.parent,pair.parent),s=R.declaration(I.source,pair.current);
   add(pair.current+": original input count",p.groups.length===s.groups.length);
   for(let j=0;j<p.groups.length;j++)add(pair.current+": unchanged original input "+j+" "+p.groups[j].name,
     p.groups[j].name===s.groups[j].name&&eq(norm(R.parse(p.groups[j].type)),norm(R.parse(s.groups[j].type))));
 }
 for(const name of I.copies){
   const a=R.declaration(I.parent,name),b=R.declaration(I.source,name);
   add("zero-credit exact helper "+name,a.header===b.header&&a.body===b.body);
 }
 for(const [name,rec] of Object.entries(I.origins))add("whole origin "+name,rec.whole_readback===true&&eq(H.fingerprint(rec.body),rec.pin));
 const admitted=JSON.parse(I.origins.parent_admission.body);
 add("actual parent admission status",admitted.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
 add("actual parent source join",admitted.source.git_blob_sha1===H.fingerprint(I.parent).git_blob_sha1);
 add("actual parent full audit join",admitted.full_literal_audit.git_blob_sha1===H.fingerprint(I.origins.parent_audit.body).git_blob_sha1);
 const declarations=[...I.source.matchAll(/^(?:(?:private|protected)\s+)?(?:theorem|def|lemma)\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
 const publics=[...I.source.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
 add("only two current public endpoints",eq(publics,I.endpointPairs.map(x=>x.current)));
 add("sole admitted parent import",eq([...I.source.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]),["OneEightLow111ZeroNineLow100FiniteExitCore"]));
 add("source four queries",([...I.source.matchAll(/^#(?:check|print axioms)\s+/gm)]).length===4);
 add("full audit four queries",([...I.audit.matchAll(/^#(?:check|print axioms)\s+/gm)]).length===4);
 add("no forbidden proof escape",!/\b(sorry|admit|native_decide|axiom|unsafe|by_contra|Nat\.reduceEq)\b/.test(R.strip(I.source)));
 add("explicit phase namespace",I.source.includes("open P196.Research.ActualAncestorPhaseClosure"));
 const e=R.declaration(I.source,"same_exit_not_six").body;
 add("same next phase index",e.includes("same_matched_ancestor_phase_step P U W j 6\n    hP room hGrowP hPU"));
 add("phase bound includes all alternatives",e.includes("⟨base,baseBound,_matched,emission⟩")&&e.includes("⟨_lower,emission⟩ | ⟨_upper,emission⟩"));
 add("existing room only",e.includes("change j+1<W at room")&&e.includes("have kL : k<L := Nat.lt_trans room"));
 add("typed row aliases retained",["change T j=","change R j=","change carry U (L-k)=1","change carry T (L-k)=1","change carry R (L-k)=1"].every(x=>e.includes(x)));
 add("endpoint proof has no omega",!/\bomega\b/.test(e));
 add("low successor carry derived from row equations",e.includes("have row := row_low U j")&&e.includes("have row := row_low T j"));
 add("all reflected successor carries derived",["nextUHigh","nextTHigh","nextRHigh"].every(n=>e.includes("have "+n+" :")));
 const f=R.declaration(I.source,"refine_existing_finite").body;
 add("same supplied finite witness destructed once",(f.match(/obtain ⟨finish,startLe,room,frames,edges,exit⟩ := finite/g)||[]).length===1);
 add("same witness fields reconstructed",f.includes("refine ⟨finish,startLe,room,frames,edges,exit,?_,notSix⟩"));
 add("existing finite transformer invokes no finite provider",!f.includes("same_zero_nine_low100_has_finite_first_exit"));
 add("base-six alternative eliminated by same emission",f.includes("notSix (emission.trans six)"));
 add("Lower alternative retained",f.includes("exact Or.inr lower"));
 const g=R.declaration(I.source,I.endpointPairs[0].current).body,w=R.declaration(I.source,I.endpointPairs[1].current).body;
 add("generic accepted finite supplier called once",(g.match(/same_zero_nine_low100_has_finite_first_exit/g)||[]).length===1);
 add("whole original22 supplier called once",(w.match(/same_selected_five_four_nine_has_finite_low100_return/g)||[]).length===1);
 add("original22 attaches whole parent",w.includes("refine ⟨parent,?_⟩"));
 add("original22 does not reselect finite witness",!w.includes("same_zero_nine_low100_has_finite_first_exit")&&w.includes("⟨matchedZero,finite⟩")&&w.includes("hcU hcT finite"));
 add("small Nat-only contradiction retains bound",R.declaration(I.source,"low010_high111_above_sixteen").header.includes("(_uBound : u≤16)"));
 add("three designated new definitions present",eq(declarations.filter(n=>/^def /m.test("def "+n)&&["ZeroNineLow100ExitWithoutSix","ZeroNineLow100FirstExitWithoutSix","FiveFourNineFiniteReturnWithoutSix"].includes(n)),["ZeroNineLow100ExitWithoutSix","ZeroNineLow100FirstExitWithoutSix","FiveFourNineFiniteReturnWithoutSix"]));
 add("exact complete new definition inventory",eq([...I.source.matchAll(/^def\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]),["ZeroNineLow100ExitWithoutSix","ZeroNineLow100FirstExitWithoutSix","FiveFourNineFiniteReturnWithoutSix"]));
 return {schema:"P196_SOURCE285_CURRENT_AUTHOR_COMPARISONS_V1",rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),retained_literal_count:I.retainedLiteralRows.length};
}
