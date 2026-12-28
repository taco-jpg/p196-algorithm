"use strict";
function canon(v){return Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;}
function same(a,b){return JSON.stringify(canon(a))===JSON.stringify(canon(b));}
function pinEq(a,b){return ["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);}
function declarations(s){
 const d=[...s.matchAll(/^(private )?(theorem|def|abbrev) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 return d.map((m,i)=>{let text=s.slice(m.index,i+1<d.length?d[i+1].index:s.length);
  text=text.split(/^#print axioms/m)[0].split(/^end /m)[0].replace(/\n\/--[\s\S]*?-\/\s*$/,"").trimEnd();
  return {name:m[3],private:!!m[1],kind:m[2],text,index:m.index,line:s.slice(0,m.index).split("\n").length};});
}
function extract(source,audit,module){
 const ds=declarations(source),ps=ds.filter(d=>!d.private),ex=[...audit.matchAll(/^example\b/gm)];
 const r={endpoints:ps.map(d=>module+"."+d.name),full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},argument_order:{},explicit_argument_counts:{},calls:{},declarations:ds};
 function args(t){let i=0,ns=[];while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]!=="(")break;let st=++i,dep=1,col=-1;
   for(;i<t.length&&dep;i++){if(t[i]==="(")dep++;if(t[i]===")")dep--;if(t[i]===":"&&dep===1&&col<0)col=i;}
   if(dep||col<0)throw Error("Malformed binder");ns.push(...t.slice(st,col).trim().split(/\s+/));}
  if(t[i]!==":")throw Error("Missing result colon");return ns;}
 if(ex.length!==ps.length)throw Error("Imported example count");
 for(let i=0;i<ps.length;i++){const d=ps[i],name=r.endpoints[i],at=d.text.indexOf(d.name)+d.name.length,end=d.text.indexOf(":=",at);
  const es=ex[i].index+ex[i][0].length,ee=audit.indexOf(":=",es),next=i+1<ex.length?ex[i+1].index:audit.length;
  r.raw_public_types[name]=d.text.slice(at,end);r.raw_expanded_types[name]=audit.slice(es,ee);
  r.full_public_types[name]=r.raw_public_types[name].trim();r.full_expanded_types[name]=r.raw_expanded_types[name].trim();
  r.argument_order[name]=args(r.raw_public_types[name]);r.explicit_argument_counts[name]=r.argument_order[name].length;
  const body=audit.slice(ee,next).split(/^#print axioms/m)[0].trim();
  const c=/^:=\s*by\s+exact\s+([A-Za-z0-9_.]+)\s+([\s\S]+)$/.exec(body);
  if(!c)throw Error("Missing exact full imported caller");r.calls[name]={name:c[1],args:c[2].trim().split(/\s+/)};
 }
 return r;
}





function run(input,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
 const R=Object.fromEntries(input.references.map(r=>[r.key,r])),T=k=>R[k].content,J=k=>JSON.parse(T(k));
 for(const [key,r]of Object.entries(R))ck("complete authenticated ordinary input: "+key,r.complete===true&&pinEq(H(r.content),r.hash));
 const source=T("current:source"),audit=T("current:audit"),api=J("current:api"),binding=J("current:binding"),donors=J("current:donors"),frames=J("current:frames"),author=J("current:author");
 const x=extract(source,audit,input.module),D=Object.fromEntries(x.declarations.map(d=>[d.name,d])),ep=x.endpoints,main=D.actual196_ten_thirteen_three_eighteen_four_predecessors.text;
 const code=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("current source whole pin",pinEq(H(source),input.source_pin));
 ck("current audit whole pin",pinEq(H(audit),input.audit_pin));
 ck("46 complete declarations:43 private and3 public",x.declarations.length===46&&x.declarations.filter(d=>d.private).length===43&&ep.length===3);
 ck("only expected current public endpoints",same(ep.map(e=>e.split(".").pop()),["admissible_one_six_twelve_fourteen_fifth_ge_six","admissible_one_six_twelve_fourteen_nine_incoming","actual196_ten_thirteen_three_eighteen_four_predecessors"]));
 const imports=[...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
 ck("only Foundation and Prefix imported",same(imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 ck("audit imports exactly current module",same([...audit.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[input.module]));
 ck("source namespace exact",source.includes("\nnamespace "+input.module+"\n")&&source.includes("\nend "+input.module+"\n"));
 ck("source and audit full raw types identical",same(x.raw_public_types,x.raw_expanded_types));
 for(const field of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){
  ck("complete API map "+field,same(x[field],api[field]));
  ck("complete actual binding map "+field,same(x[field],binding.api_fields[field]));
 }
 for(const [i,e]of ep.entries()){
  ck("raw complete type byte count "+e,H(x.raw_public_types[e]).bytes===input.expected_raw_bytes[i]);
  ck("trimmed complete type byte count "+e,H(x.full_public_types[e]).bytes===input.expected_trimmed_bytes[i]);
  ck("source explicit callers "+e,same(x.argument_order[e],input.expected_argument_orders[i])&&x.explicit_argument_counts[e]===input.expected_argument_orders[i].length);
  ck("full imported exact caller "+e,x.calls[e].name===e&&same(x.calls[e].args,x.argument_order[e]));
  ck("API imported caller "+e,same(api.audit_callers[e],x.calls[e])&&api.audit_call_text[e]===e+" "+x.argument_order[e].join(" "));
 }
 ck("numeric three imported/full endpoint counts",api.explicit_imported_types===3&&api.full_type_count===3&&api.full_endpoint_count===3&&api.full_expanded_audit_matches_public_type_byte_for_byte===true);
 for(const role of ["source","audit"]){
  const origin=role==="source"?input.source_commit:input.audit_commit,rec=R["current:"+role];
  for(const alias of [role+"_commit",role+"_origin_commit",role+"_origin"])ck("exact SHA-string API alias "+alias,typeof api[alias]==="string"&&api[alias]===origin);
  ck("complete current API "+role+" identity",api[role].commit===origin&&api[role].path===rec.path&&pinEq(api[role],rec.hash));
  ck("complete actual binding "+role+" identity",binding[role].commit===origin&&binding[role].path===rec.path&&pinEq(binding[role],rec.hash));
 }
 for(const t of ["source","audit"]){
  const txt=t==="source"?source:audit;
  ck("three exact axiom commands in "+t,same([...txt.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),ep));
  ck("matching declared axiom command map "+t,same(api[t+"_axiom_commands"],ep));
  for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])ck("standard option "+t+" "+opt,txt.includes("set_option "+opt+"\n"));
 }
 ck("no proof holes or added axiom declarations",!/\b(sorry|admit|axiom|native_decide)\b/.test(code)&&!/^#(?:eval|check_failure)/m.test(code));
 ck("no unavailable tactics or unsafe opaque declaration",!/\b(by_contra|norm_num|unsafe|opaque)\b/.test(code));
 ck("only declared public axiom prints and no evaluation",same([...code.matchAll(/^#(\w+)/gm)].map(m=>m[1]),["print","print","print"]));
 const roles={"accepted-utility":"donor:accepted42","b30f-reviewed":"donor:b30f","lane158-author-only":"donor:4efb"};
 const donorMaps=Object.fromEntries(Object.entries(roles).map(([role,key])=>[role,Object.fromEntries(declarations(T(key)).map(d=>[d.name,d]))]));
 ck("exact28 literal donor declarations",donors.declarations.length===28);
 ck("donor role partition12+13+3",same(Object.keys(roles).map(role=>donors.declarations.filter(d=>d.role===role).length),[12,13,3]));
 for(const d of donors.declarations){
  const a=D[d.name],b=donorMaps[d.role][d.name],rec=R[roles[d.role]];
  ck("complete donor body and pin "+d.name,a&&b&&a.text===b.text&&pinEq(H(a.text),d.declaration_pin)&&pinEq(rec.hash,d.origin)&&rec.ref===d.origin.commit&&rec.path===d.origin.path);
 }
 const adapted=frames.frames;
 ck("four complete donor-to-current adaptation frames",adapted.length===4);
 for(const f of adapted)ck("complete inspected adaptation "+f.donor,T("donor:b30f").includes(f.before)&&source.includes(f.after)&&f.before!==f.after);
 const ar=J("donor:accepted42_result"),a42=ar.accepted.find(a=>a.module==="P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier");
 ck("accepted utility ordinary result is valid",ar.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&ar.transcript_valid===true&&ar.checks_failed===0);
 ck("utility source exactly matches accepted result",a42&&a42.original_source_packet_commit===R["donor:accepted42"].ref&&a42.source_bytes===H(T("donor:accepted42")).bytes&&a42.source_sha256===H(T("donor:accepted42")).sha256);
 ck("utility has retained three accepted stages",a42.stage_receipts.length===3&&a42.stage_receipts.every(s=>s.status==="PASS"));
 const br=J("donor:b30f_genuine");
 ck("b30f genuine strict status and exact source",br.schema==="p196-independent-source-api-review-v1"&&br.status==="SOURCE_API_PASS_NATIVE_PENDING"&&br.source_origin===R["donor:b30f"].ref&&pinEq(br.source,R["donor:b30f"].hash)&&br.checks_failed===0);
 ck("b30f remains native pending",br.native_acceptance===false&&br.kernel_verified===false);
 ck("4efb whole-module approval not inferred",donors.whole_origin_status["lane158-author-only"].includes("pending")&&author.source_only_donor_status["lane158-author-only"].includes("Only three"));
 const fd=T("supplier:foundation"),pr=T("supplier:prefix");
 ck("Foundation exact accepted ordinary pin",H(fd).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&H(fd).bytes===218799);
 ck("Prefix exact ordinary pin",H(pr).git_blob==="bddb63494cb05566e4013ecc37bb0ad00c35c7d6"&&H(pr).bytes===11637);
 const F=Object.fromEntries(declarations(fd).map(d=>[d.name,d])),P=Object.fromEntries(declarations(pr).map(d=>[d.name,d]));
 for(const n of ["folded_carry_transition","next_column_no_overflow","next_column_overflow_outer","folded_delay_update","folded_emission_overflow","carry_bounded","representation_next","canonical_admissible","decimalLength_of_canonical","numeric196_width_bounds"])ck("complete Foundation supplier declaration "+n,!!F[n]);
 ck("Admissible symmetry and central parity retained",F.Admissible.text.includes("q i = q (L - 1 - i)")&&F.Admissible.text.includes("% 2 = 0"));
 ck("Canonical positivity/digit/value contract retained",F.Canonical.text.includes("0 < L")&&F.Canonical.text.includes("value d L = n"));
 ck("actual numeric196 width upper bound exact",F.numeric196_width_bounds.text.includes("Canonical (Lychrel196.orbit 196 K) e W")&&F.numeric196_width_bounds.text.includes("2*W ≤ K+7"));
 ck("Prefix nongrowing outer lower bound applies to Admissible",P.no_overflow_outer_ge_two.text.includes("(ha : Admissible L q)")&&P.no_overflow_outer_ge_two.text.includes("(hc : carry q L = 0)")&&P.no_overflow_outer_ge_two.text.includes("2 ≤ nextColumns q L 0"));
 ck("SAME canonical column uniqueness is used by predecessor utility",D.same_canonical_columns.text.includes("value_injective d e L")&&D.actual_predecessor.text.includes("same_canonical_columns")&&D.actual_predecessor.text.includes("(hcols i hi).symm.trans heq.symm"));
 const profiles=[
 ["incoming_ten_thirteen_three_eighteen_profile","[5,6,11,18]","[0,0,0,1,1]","[0,0,1,1,1]","ten_thirteen_forces_nongrowing"],
 ["incoming_five_six_eleven_eighteen_profile","[2,13,5,9]","[0,0,1,0,0]","[0,1,0,0,0]","five_six_eleven_eighteen_forces_nongrowing"],
 ["incoming_two_thirteen_five_nine_profile","[1,6,12,14]","[0,0,0,1,1]","[0,0,1,1,0]","two_thirteen_forces_nongrowing"]];
 for(const[n,cols,lo,hi,reject]of profiles){
  const d=D[n].text;ck("exact nongrowing predecessor profile "+n,[cols,lo,hi,"carry p L = 0 ∧ nextWidth p L = L"].every(v=>d.includes(v)));
  ck("full physical branch exclusion "+n,d.includes("have hng := "+reject)&&d.includes("(ha : Admissible L p)")&&d.includes("(hL : 4 ≤ L)"));
 }
 ck("middle growing exclusion uses fourth18 not lower profile14",D.five_six_eleven_eighteen_forces_nongrowing.text.includes("(h3 : nextColumns p L 3 = 18)")&&D.five_six_eleven_eighteen_forces_nongrowing.text.includes("five_six_eleven_third_scalar")&&D.five_six_eleven_eighteen_forces_nongrowing.text.includes("rw [h3,hp2,hl3,hc1] at he3"));
 ck("free-parameter scalar binary cases keep quotient/emission guards",D.one_six_twelve_fourteen_fourth_scalar.text.includes("(_hback : c = (x+t)/10)")&&D.one_six_twelve_fourteen_fourth_scalar.text.includes("14 = (x+b)%10+(7+9*b+c)%10")&&D.one_six_twelve_fourteen_fourth_scalar.text.includes("x = 7+9*c ∧ (x+b)/10 = c"));
 ck("same third scalar reused as actual fifth with c/t/u",D.admissible_one_six_twelve_fourteen_nine_incoming.text.includes("one_five_eleven_nine_fourth_scalar\n    (p 4) c t u"));
 ck("fifth reflected summand lower bound is uniform in both bits",D.seven_reflected_lower.text.includes("6 ≤ (7+9*c+t)%10")&&D.seven_reflected_lower.text.includes("(hc : c ≤ 1) (ht : t ≤ 1)"));
 ck("small-source reflection cases4 and5 preserve actual index identities",D.one_six_twelve_fourteen_growing_profile.text.includes("L = 4 ∨ L = 5")&&D.one_six_twelve_fourteen_growing_profile.text.includes("L-1-0 = 3")&&D.one_six_twelve_fourteen_growing_profile.text.includes("L-1-1 = 3"));
 ck("first local theorem establishes fifth fit before emission",D.admissible_one_six_twelve_fourteen_fifth_ge_six.text.includes("hL6")&&D.admissible_one_six_twelve_fourteen_fifth_ge_six.text.includes("growing_emission p L 4"));
 ck("local width6/7/8 rejection compares SAME reflected fifth",["L = 6 ∨ L = 7 ∨ L = 8","L-1-1 = 4","L-1-2 = 4","L-1-3 = 4"].every(v=>D.admissible_one_six_twelve_fourteen_nine_incoming.text.includes(v)));
 ck("width9 uses central parity and same carry4",["ha.2.2.2.2 4","rw [hp4] at hpar","L-5 = 4","exact hlow.2.2.2.2"].every(v=>D.admissible_one_six_twelve_fourteen_nine_incoming.text.includes(v)));
 ck("width10 retains u=t by SAME carry5",["L = 10 → u = t","L-5 = 5","exact hl5"].every(v=>D.admissible_one_six_twelve_fourteen_nine_incoming.text.includes(v)));
 ck("growing reflected lets explicitly exposed",D.one_six_twelve_fourteen_growing_profile.text.includes("change [carry p L,a,b,c,t] = [1,a,b,c,t]\n    rw [hg]"));
 ck("second local theorem exposes u instead of substituting let",D.admissible_one_six_twelve_fourteen_nine_incoming.text.includes("carry p (L-4),u] = [1,a,b,c,t,u]"));
 ck("exceptional ninth input/output wrap explicitly preserved",D.ng_one_zero_large_fifth.text.includes("(_hy : y ≤ 9) (_hmin : 6 ≤ x)")&&D.ng_one_zero_large_fifth.text.includes("x = 9 ∧ y = 9 ∧ a = 1 ∧ b = 0"));
 ck("exact later fifth cells retained",D.ng_nine_zero_zero.text.includes("NgCell 9 0 0 y a b")&&D.ng_nine_zero_zero.text.includes("y = 18 ∧ a = 0 ∧ b = 0")&&D.ng_eighteen_one_one.text.includes("NgCell 18 1 1 y a b")&&D.ng_eighteen_one_one.text.includes("a = 1 ∧ y = 17+b"));
 ck("four actual predecessor extractions only",([...main.matchAll(/:=\s*\n\s*actual_predecessor /g)].length===4));
 ck("all three nested clock conversions use Nat.sub_sub",([...main.matchAll(/simpa only \[Nat.sub_sub,Nat.reduceAdd\] using hcan[QRS]raw/g)].length===3));
 ck("positive clocks are extracted from SAME canonical widths",["actual_positive_clock k W d hcanon hW","actual_positive_clock (k-1) W p hcanP hW","actual_positive_clock (k-2) W q hcanQ hW","actual_positive_clock (k-3) W r hcanR hW"].every(v=>main.includes(v)));
 ck("all four target-index bounds originate in original W>=5",["h0W : 0 < W","h1W : 1 < W","h2W : 2 < W","h3W : 3 < W","h4W : 4 < W"].every(v=>main.includes(v)));
 ck("lower bound obtained from SAME actual s and transported at4",main.includes("admissible_one_six_twelve_fourteen_fifth_ge_six (columnSum s L) L haS hL")&&main.includes("rw [hjoinS 4 h4W] at hmin"));
 ck("Q fourth cap uses SAME reflected high4",main.includes("high_transition (columnSum q W) W 4 haQ h4W")&&main.includes("rw [hhighQ.2.2.2.2] at hbackQ4"));
 ck("exceptional R fifth uses SAME Q cap and S lower bound",main.includes("(hjoinR 4 h4W)) hQ4cap hmin"));
 ck("same Q fifth is transported to P fifth",main.includes("(hjoinQ 4 h4W)")&&main.includes("rw [hQ4] at hcellQ4")&&main.includes("ng_nine_zero_zero _ _ _ hcellQ4"));
 ck("same P fifth determines original target fifth",main.includes("(hjoinP 4 h4W)")&&main.includes("rw [hP4] at hcellP4")&&main.includes("ng_eighteen_one_one _ _ _ hcellP4"));
 ck("v is SAME P reflected carry and both values remain",main.includes("let v := carry (columnSum p W) (W-5)")&&main.includes("have hv : v ≤ 1")&&main.includes("columnSum d W 4 = 17+v"));
 ck("selected fifth applies to existing SAME s",main.includes("admissible_one_six_twelve_fourteen_nine_incoming (columnSum s L) L haS hL")&&main.includes("((hjoinS 4 h4W).trans hR4)"));
 ck("width lower bound rules out10 on SAME r",main.includes("fifth_width_eleven (columnSum r W) W hW10 hRl5 hRh5"));
 ck("pure width proof compares carry5 with carry(W-5)",D.fifth_width_eleven.text.includes("(hlo : carry p 5 = 1) (hhi : carry p (W-5) = 0)")&&D.fifth_width_eleven.text.includes("rw [hi,hlo] at hhi"));
 ck("clock17 applies old width bound to SAME s at k-4",main.includes("canonical_clock_width_upper (k-4) L s hcanS")&&main.includes("fourth_clock_seventeen k L hL10 hclockS"));
 ck("clock arithmetic isolated from large existential history",D.fourth_clock_seventeen.text.includes("(hcap : 2*L ≤ (k-4)+7)")&&!D.fourth_clock_seventeen.text.includes("Canonical"));
 ck("full current premise remains W>=5 with no additional clock",x.raw_public_types[ep[2]].includes("(hW : 5 ≤ W)")&&!x.argument_order[ep[2]].some(n=>/^hk/.test(n)));
 for(const p of input.expected_profiles){
  const ty=x.raw_public_types[ep[2]],row=p.row,w=p.width;
  ck("SAME canonical and admissibility for "+row,ty.includes("Canonical (orbit 196 ("+p.clock+")) "+row+" "+w)&&ty.includes("Admissible "+w+" (columnSum "+row+" "+w+")"));
  const cols="[0,1,2,3,4]";void cols;
  ck("complete five-column vector for "+row,ty.includes("[columnSum "+row+" "+w+" 0,columnSum "+row+" "+w+" 1,columnSum "+row+" "+w+" 2,columnSum "+row+" "+w+" 3,columnSum "+row+" "+w+" 4] = "+p.columns));
  ck("complete six low carries for "+row,ty.includes(Array.from({length:6},(_,i)=>"carry (columnSum "+row+" "+w+") "+i).join(",")+"] = "+p.low));
  ck("complete six high carries for "+row,ty.includes(["carry (columnSum "+row+" "+w+") "+w,...[1,2,3,4,5].map(i=>"carry (columnSum "+row+" "+w+") ("+w+"-"+i+")")].join(",")+"] = "+p.high));
 }
 const ty=x.raw_public_types[ep[2]];
 for(const[a,b,w]of [["p","d","W"],["q","p","W"],["r","q","W"],["s","r","L"]])ck("full pointwise column join "+a+" to "+b,ty.includes("nextColumns (columnSum "+a+" "+w+") "+w+" i = columnSum "+b+" W i"));
 ck("retained widths and both side clocks",ty.includes("11 ≤ W ∧ 17 ≤ k")&&ty.includes("10 ≤ L ∧ L+1 = W ∧ L = W-1")&&ty.includes("k-4 < k-3")&&ty.includes("(L = 10 → u = t)"));
 ck("entire predecessor tuple returned unchanged",main.includes("hcanP,hcanQ,hcanR,hcanS,haP,haQ,haR,haS,hclocks,hL10,hLW,hLsub,\n    hnextP,hnextQ,hnextR,hnextS,hjoinP,hjoinQ,hjoinR,hjoinS,hngP,hngQ,hngR,hgS"));
 const G=input.actual_git;
 ck("actual source commit/tree and sole parent",G.core_path.commit.sha===input.source_commit&&G.core_path.commit.tree.sha===binding.source_tree&&same(G.core_path.commit.parents.map(p=>p.sha),binding.source_parents));
 ck("actual binding sole source parent",G.binding_commit.sha===input.binding_commit&&same(G.binding_commit.parents.map(p=>p.sha),[input.source_commit]));
 ck("actual author final source/audit subtree literal",G.final_path.commit.sha===input.author_final&&G.final_sources_tree.sha===G.core_sources_tree.sha);
 for(const role of ["source","audit"]){
  const rec=R["current:"+role],leaf=G.core_sources_tree.tree.find(t=>t.path===rec.path.split("/").pop());
  ck("actual source-tree leaf "+role,leaf&&leaf.mode==="100644"&&leaf.type==="blob"&&leaf.sha===rec.hash.git_blob&&leaf.size===rec.hash.bytes);
 }
 ck("no source-only donor is a new Lean import",!imports.some(s=>/OneFiveThirteen|TenThirteenThreeNine|TenFourTwelveEighteen/.test(s)));
 ck("author409 attributed separately not approval",author.source_api_checks.passed===409&&author.source_api_checks.failed===0&&author.independent_review_claimed===false&&author.native_acceptance===false);
 ck("source-only limitation remains explicit",source.includes("SOURCE_ONLY_UNCOMPILED")&&api.native_acceptance===false&&api.source_genuine_review_pending===true);
 return {schema:"p196-ten-thirteen-three-eighteen-independent-checks-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks};
}

function checkReport(report,input,H,result){
 const C=[],ck=(name,pass)=>C.push({name,pass:!!pass}),R=Object.fromEntries(input.references.map(r=>[r.key,r]));
 const x=extract(R["current:source"].content,R["current:audit"].content,input.module);
 ck("exact standard review schema",report.schema==="p196-independent-source-api-review-v1");
 ck("exact source-only PASS status",report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&report.native_acceptance===false&&report.checks_failed===0&&same(report.blockers,[]));
 ck("exact actual source snapshot",report.reviewed_commit===input.source_commit&&report.source_core_tree===input.actual_git.core_path.commit.tree.sha);
 ck("exact current module and full endpoints",report.module===input.module&&same(report.endpoints,x.endpoints));
 for(const role of ["source","audit"]){
  const r=R["current:"+role],origin=role==="source"?input.source_commit:input.audit_commit;
  for(const alias of [role+"_commit",role+"_origin",role+"_origin_commit"])ck("strict SHA-string "+alias,report[alias]===origin&&typeof report[alias]==="string");
  ck("nested "+role+" complete path and hash",report[role].commit===origin&&report[role].path===r.path&&pinEq(report[role],r.hash));
  ck("flat "+role+" path/hash aliases",report[role+"_origin_path"]===r.path&&report[role+"_path"]===r.path&&report[role+"_sha256"]===r.hash.sha256&&report[role+"_git_blob"]===r.hash.git_blob);
 }
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("complete standard map "+k,same(report[k],x[k]));
 ck("raw audit equality checked and asserted",same(x.raw_public_types,x.raw_expanded_types)&&report.full_expanded_audit_matches_public_type_byte_for_byte===true);
 ck("numeric three imported/full type aliases",Number.isInteger(report.explicit_imported_types)&&report.explicit_imported_types===3&&report.full_type_count===3&&report.full_endpoint_count===3);
 ck("raw and trimmed type byte counts",same(report.complete_raw_type_bytes,[226,714,3513])&&same(report.complete_trimmed_type_bytes,[220,708,3507]));
 ck("all full imported callers",same(report.audit_callers,x.calls)&&same(Object.values(report.explicit_argument_counts),[8,9,9]));
 ck("source and audit axiom commands",same(report.source_axiom_commands,x.endpoints)&&same(report.audit_axiom_commands,x.endpoints));
 ck("standard representation qualifiers",report.source_review_representation==="standard-endpoint-maps-trimmed"&&report.explicit_imported_types_representation==="numeric-count");
 ck("46/43/3 complete scope and28 literal donors",report.declaration_scope.whole_declarations===46&&report.declaration_scope.private===43&&report.declaration_scope.public===3&&report.literal_donor_custody.length===28);
 ck("fresh current check count exact",report.checks_passed===result.checks_passed&&result.checks_failed===0);
 ck("whole input counts exact",report.complete_input_reference_count===input.references.length&&report.complete_input_reference_bytes===input.references.reduce((n,r)=>n+r.hash.bytes,0));
 ck("current binding and author final exact",report.source_binding_commit===input.binding_commit&&report.author_final===input.author_final);
 ck("author409 separate and not rerun",report.author_checks_separately_attributed.checks_passed===409&&report.author_checks_separately_attributed.replayed===false&&report.author_checks_separately_attributed.independent_credit===0);
 ck("current author and reviewer are distinct",report.source_author==="Serotine134"&&report.reviewer_agent==="/root/v1_minimal_review"&&report.reviewer_participation.current_source_author===false&&report.independent_review===true);
 ck("historical utility authorship is disclosed",report.reviewer_participation.historical_task42_utility_parent_author===true&&report.reviewer_participation.current_scalar_contributor===false);
 ck("17 substantive whole-source findings",report.findings.length===17&&report.findings.every(f=>f.id&&f.subject&&f.finding));
 ck("reviewer input correction disclosed only",report.reviewer_only_corrections.length===1&&report.reviewer_only_corrections[0].candidate_change===false&&same(report.candidate_source_corrections,[]));
 ck("no compiler or observed axiom claim",report.lean_compiler_invoked===false&&report.lean_parse_verified===false&&report.kernel_verified===false&&report.observed_axioms===null);
 ck("no P196 resolution",report.p196_resolved===false);
 ck("accepted donor credit stays local to historical module",report.accepted_donor_qualification.native_acceptance_of_donor_only===true&&report.accepted_donor_qualification.accepted_proof_replays===0&&report.native_acceptance===false);
 ck("b30f review scope not replayed",report.reused_genuine.commit==="6347585294fb34b416caae74cc56735dfe82bdbb"&&report.reused_genuine.replayed===false&&report.reused_genuine.native_acceptance===false);
 ck("author-only4efb scope qualified",report.source_only_donor_qualification.includes("not the entire donor"));
 for(const[k,v]of Object.entries(report.operations))ck("zero prohibited/repeated operation "+k,v===0);
 return {schema:"p196-ten-thirteen-three-eighteen-independent-report-contract-v1",status:C.every(c=>c.pass)?"PASS":"FAIL",checks_passed:C.filter(c=>c.pass).length,checks_failed:C.filter(c=>!c.pass).length,checks:C};
}
module.exports={run,checkReport,extract,same,pinEq};
