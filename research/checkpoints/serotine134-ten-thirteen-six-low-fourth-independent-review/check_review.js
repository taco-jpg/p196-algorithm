function checkLowFourth(B,I,H){
 const checks=[],check=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=B.source,A=B.audit,P=JSON.parse(B.api),D=JSON.parse(B.delta),T=JSON.parse(B.status),dep=JSON.parse(B.dependencies),AR=JSON.parse(B.author_report),receipt=JSON.parse(B.author_receipt),prior=JSON.parse(B.donor_genuine);
 const declarations=s=>{const m=[...s.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)],o={};for(let i=0;i<m.length;i++){let b=s.slice(m[i].index,m[i+1]?.index??s.length);b=b.split(/\n(?:#print axioms|end )/)[0].replace(/\n\/--[\s\S]*$/,"").trimEnd();o[m[i][1]]=b;}return o;};
 const dec=declarations(S),old=declarations(B.donor_source);
 const rawOf=(s,n)=>{const p="theorem "+n,a=s.indexOf(p);if(a<0)throw Error("missing");const b=s.indexOf(":= by",a+p.length);return s.slice(a+p.length,b);};
 const ep=P.endpoints[0],n=ep.split(".").pop(),raw=rawOf(S,n),full=raw.trim();
 const binders=t=>{const out=[];let i=0;while(i<t.length){while(/\s/.test(t[i]||""))i++;if(t[i]!=="(")break;let j=i+1,d=1;for(;j<t.length&&d;j++){if(t[j]==="(")d++;if(t[j]===")")d--;}const g=t.slice(i+1,j-1);out.push(...g.slice(0,g.indexOf(":")).trim().split(/\s+/));i=j;}return out;};
 const args=binders(raw);
 check("thirteen whole ordinary references",Object.keys(B).length===13&&Object.keys(I.references).length===13);
 for(const[k,r]of Object.entries(I.references)){check("full reference pin "+k,eq(H(B[k]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));check("exact ordinary locator "+k,typeof r.commit==="string"&&/^[a-f0-9]{40}$/.test(r.commit)&&typeof r.path==="string"&&!/ORIGINAL_LOG|\.olean$|\.zip$|\.tar$|\.bin$/.test(r.path));}
 for(const[k,m]of Object.entries(I.metadata))check("whole actual metadata "+k,eq(H(m.body),m.pin)&&m.url.startsWith("https://api.github.com/repos/taco-jpg/p196-algorithm/"));
 const meta=Object.fromEntries(Object.entries(I.metadata).map(([k,v])=>[k,JSON.parse(v.body)]));
 check("actual source core tree",meta["core-meta"].sha===I.source_core&&meta["core-meta"].tree.sha===I.source_tree);
 check("actual author sole parent",meta["author-meta"].parents.length===1&&meta["author-meta"].parents[0].sha===I.source_core);
 check("actual final sole author parent",meta.meta.parents.length===1&&meta.meta.parents[0].sha===I.author&&meta.meta.sha===I.author_final);
 check("exact core seven additions",meta["core-diff"].files.length===7&&meta["core-diff"].files.every(x=>x.status==="added"));
 check("exact author eight additions",meta["author-diff"].files.length===8&&meta["author-diff"].files.every(x=>x.status==="added"));
 check("exact final one receipt addition",meta["final-diff"].files.length===1&&meta["final-diff"].files[0].status==="added"&&meta["final-diff"].files[0].filename.endsWith("/PUBLICATION_READBACK.json"));
 for(const k of ["source","audit"]){const r=I.references[k];check("actual current leaf "+k,meta["core-diff"].files.some(x=>x.filename===r.path&&x.sha===r.git_blob));check("current core authority "+k,r.commit===I.source_core);}
 const imports=[...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
 check("only two accepted imports",eq(imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 check("exact dependency rows",dep.dependencies.length===2&&eq(dep.dependencies.map(x=>x.module),imports));
 check("no unaccepted Lean import",imports.every(x=>dep.dependencies.some(y=>y.module===x&&typeof y.accepted_key==="string")));
 check("sole current audit import",A.startsWith("import "+I.module+"\n")&&(A.match(/^import /gm)||[]).length===1);
 for(const x of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])check("strict source/audit option "+x,S.includes(x)&&A.includes(x));
 check("no holes or unavailable tactic",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(S.replace(/^#print axioms.*$/gm,"")));
 check("34 complete declarations",Object.keys(dec).length===34);
 check("one public and33 private",(S.match(/^theorem /gm)||[]).length===1&&(S.match(/^private (?:theorem|def) /gm)||[]).length===33);
 check("complete donor actual identity",eq(D.donor,{...I.references.donor_source,source_api_final:"731dcd3a81c82cd7abb9c0ea46b33add9ada1262",native_status:"SOURCE_API_PASS_NATIVE_PENDING"}));
 check("27 literal utilities",D.literal_utilities.length===27);
 for(const d of D.literal_utilities){check("literal donor whole body "+d.name,dec[d.name]===old[d.name]);check("literal donor whole pin "+d.name,eq(H(dec[d.name]+"\n"),{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob}));}
 check("seven full before-after bodies",D.changed_declarations.length===7);
 for(const d of D.changed_declarations){check("exact original changed body "+d.old_name,old[d.old_name]===d.before.trimEnd());check("exact current changed body "+d.new_name,dec[d.new_name]===d.after.replace(/\b\w+\b/g,w=>D.rename_map[w]||w).trimEnd());check("exact declaration rename "+d.new_name,D.rename_map[d.old_name]===d.new_name);}
 check("donor genuine distinct current source only",prior.schema==="p196-independent-source-api-review-v1"&&prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.native_acceptance===false);
 check("donor genuine source matches",prior.source_origin_commit===I.references.donor_source.commit&&eq(prior.source,I.references.donor_source));
 check("full public endpoint exact",ep===I.module+".actual196_ten_thirteen_six_low_fourth_impossible"&&P.endpoints.length===1);
 for(const f of ["raw_public_types","raw_expanded_types"])check("complete "+f,Object.keys(P[f]).length===1&&P[f][ep]===raw);
 for(const f of ["full_public_types","full_expanded_types"])check("complete "+f,Object.keys(P[f]).length===1&&P[f][ep]===full);
 check("complete raw277 bytes269 chars",H(raw).bytes===277&&raw.length===269);
 check("complete trimmed271 bytes",H(full).bytes===271);
 check("exact13 caller order",eq(args,["k","W","d","b","c","hb","hc","hcanon","hW","h0","h1","h2","h3"])&&eq(args,P.argument_order[ep])&&P.explicit_argument_counts[ep]===13);
 check("numeric one imported type",P.explicit_imported_types===1&&typeof P.explicit_imported_types==="number");
 check("full audit byte equality",A.includes("example"+raw+":= by"));
 check("audit exact caller application",A.includes("exact "+ep+"\n    "+args.join(" ")));
 check("source axiom print resolves within namespace",S.includes("namespace "+I.module)&&S.includes("#print axioms "+n+"\nend "+I.module));
 check("audit qualified print",A.includes("#print axioms "+ep));
 const scalarSpecs=[
 ["ng_one_bit_low_fourth","NgCell x 1 b (4+9*c) a d","x = 1+10*b+5*c ∧ a = b ∧ d = 1-c"],
 ["ng_zero_zero_low_fourth","NgCell x 0 0 (1+10*b+5*c) a d","x = 5*b+3*c ∧ a = 0 ∧ d = 1-c"],
 ["ng_one_zero_low_fourth","NgCell x 1 0 (5*b+3*c) a d","x = 2*b+c ∧ a = 0 ∧ d = b*c"]
 ];
 for(const[n,pre,post]of scalarSpecs){const b=dec[n];check("full new scalar premise "+n,b.includes(pre));check("full new scalar conclusion "+n,b.includes(post));check("symbolic two-bit bounds "+n,b.includes("(_hb : b ≤ 1) (_hc : c ≤ 1)"));check("named scalar parameter cases "+n,b.includes("rcases hbCases with rfl | rfl <;> rcases hcCases with rfl | rfl"));check("all complete cell equations "+n,b.includes("rcases hn with ⟨_hx,_ha,_hd,_hl,_hh,_hy⟩"));check("ordinary omega scalar proof "+n,b.includes("all_goals refine ⟨?_,?_,?_⟩ <;> omega")&&!/\blet\b/.test(b));}
 const profileSpecs=[
 ["incoming_ten_thirteen_low_fourth_profile","[5,6,13+4*b,1+10*b+5*c]","[0,0,0,1,b]","[0,0,1,b,1-c]","growing_ten_thirteen_impossible"],
 ["incoming_five_six_low_fourth_profile","[2,13,6+2*b,5*b+3*c]","[0,0,1,0,0]","[0,1,0,0,1-c]","growing_five_six_high_third_impossible"],
 ["incoming_two_thirteen_low_fourth_profile","[1,6,13+b,2*b+c]","[0,0,0,1,0]","[0,0,1,0,b*c]","growing_two_thirteen_impossible"]
 ];
 for(const[n,...formulas]of profileSpecs){for(const x of formulas)check("complete current profile "+n+" : "+x,dec[n].includes(x));check("ordinary negative carry case "+n,dec[n].includes("by_cases hn : carry p L = 0")&&dec[n].includes("apply False.elim"));check("all four original output cells "+n,[0,1,2,3].every(i=>dec[n].includes("ng_cell p L "+i+" ")));check("full row and both carry maps "+n,dec[n].includes("refine ⟨hng,?_,?_,?_⟩"));}
 const main=dec[n];
 for(const[clock,row]of[["k","d"],["(k-1)","p"],["((k-1)-1)","q"]])check("SAME actual predecessor "+clock,main.includes("actual_predecessor "+clock+" W "+row));
 for(const[g,width]of[["P","L"],["Q","J"],["R","M"]]){check("full four-column join "+g,[0,1,2,3].every(i=>main.includes("hjoin"+g+" "+i+" (by omega)")));check("same NG width "+g,main.includes("simpa only [nextWidth,if_pos hng"+g+"] using hnext"+g)&&main.includes("subst "+width));}
 for(const x of ["incoming_ten_thirteen_low_fourth_profile (columnSum p L) L b c","incoming_five_six_low_fourth_profile (columnSum q J) J b c","incoming_two_thirteen_low_fourth_profile (columnSum r M) M b c","actual_positive_clock k W d hcanon hW","actual_positive_clock (k-1) W p hcanP hW","actual_positive_clock ((k-1)-1) W q hcanQ hW","rcases hbCases with hb0 | hb1","actual196_one_six_thirteen_fourth_ge_seven","actual196_one_six_fourteen_fourth_ge_eight","(((k-1)-1)-1) W r hcanR hW hr.1 hr.2.1 hr2"])check("complete actual terminal assembly "+x,main.includes(x));
 check("no b/c restriction silently added",args.length===13&&raw.includes("(hb : b ≤ 1) (hc : c ≤ 1)")&&!raw.includes("b*c"));
 check("source-only status preserved",T.status==="SOURCE_ONLY_UNCOMPILED"&&T.compile_attempted===false&&T.native_acceptance===false);
 check("author53 remains attributed",AR.source_checks_passed===53&&AR.source_checks_failed===0&&AR.native_acceptance===false);
 check("source author receipt exact pins",receipt.source_commit===I.source_core&&receipt.author_commit===I.author&&receipt.whole_files.some(x=>x.file==="sources/TenThirteenSixLowFourthCut.lean.txt"&&x.git_blob===I.references.source.git_blob));
 const evidence=JSON.parse(B.scalar_evidence);
 check("saved diagnostic remains documentary",evidence.case_count===12&&evidence.state_count===912&&evidence.satisfying_assignments===11&&evidence.counterexamples.length===0&&evidence.status==="FINITE_NEW_SCALAR_DIAGNOSTIC_NOT_KERNEL_PROOF");
 check("no contradictory-cell satisfying witness",evidence.results.find(x=>x.name==="ng_one_zero_low_fourth").cases.find(x=>x.b===0&&x.c===0).satisfying.length===0);
 return{schema:"p196-low-fourth-independent-source-api-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,module:I.module,endpoints:[ep],raw_public_types:{[ep]:raw},full_public_types:{[ep]:full},argument_order:{[ep]:args},explicit_argument_counts:{[ep]:args.length},literal_donors:27,new_or_adapted_bodies:7,native_processes:0,author_suite_executions:0,retained_scalar_census_executions:0,arithmetic_enumeration_executions:0};
}
