function reviewCandidate(C,H) {
 const checks=[],add=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(x,y)=>x.bytes===y.bytes&&x.sha256===y.sha256&&x.git_blob===y.git_blob;
 const core="33a40c0a00da279772fc32e5c001ca40ba50eee4",final="8e6bcb4a8a15ec6cf1569883af7bd87c5b75c02d",prefix=C.source_prefix;
 const F=C.author_files,FF=C.author_final_files,M=JSON.parse(F["AUTHOR_INPUTS_MANIFEST.json"]);
 const I=JSON.parse(M.parts.map(p=>F[p.path]).join("")),S=F["sources/TenSeventeenThirteenObstruction.lean.txt"],A=F["sources/ImportedAudit.lean.txt"];
 function declarations(text){const m=[...text.matchAll(/^(private )?(def|theorem)\s+([A-Za-z0-9_]+)/gm)];return m.map((x,i)=>{let end=i+1<m.length?m[i+1].index:text.indexOf("\n#print axioms",x.index);if(end<0)end=text.length;const whole=text.slice(x.index,end),at=whole.indexOf(":=");return{name:x[3],private:!!x[1],kind:x[2],whole,raw:whole.slice(x[0].length,at),body:whole.slice(at+2)};});}
 function args(raw){let p=0,out=[];while(p<raw.length){while(/\s/.test(raw[p]||""))p++;if(raw[p]!=="(")break;const start=++p;let n=1;for(;p<raw.length&&n;p++){if(raw[p]==="(")n++;if(raw[p]===")")n--;}if(n)throw Error("unbalanced binder");const b=raw.slice(start,p-1),i=b.indexOf(":");out.push(...b.slice(0,i).trim().split(/\s+/));}return out;}
 function balanced(raw){const left="([{⟨",right=")]}⟩",stack=[];for(const ch of raw){if(left.includes(ch))stack.push(ch);else if(right.includes(ch)&&stack.pop()!==left[right.indexOf(ch)])return false;}return stack.length===0;}
 function bound(b){const cm=C.git_metadata["commits/"+b.commit];if(!cm||b.parents.length!==b.path.split("/").length)return false;let current=cm.tree.sha;for(let i=0;i<b.parents.length;i++){const p=b.parents[i],t=C.git_metadata["trees/"+p.tree];if(p.tree!==current||!t||t.truncated)return false;const e=t.tree.find(e=>e.path===b.path.split("/")[i]);if(!e||e.sha!==p.entry.sha||e.mode!==p.entry.mode||e.type!==p.entry.type)return false;current=e.sha;}return current===b.entry.sha;}
 function diff(a,b,path="",out=[]){if(a===b)return out;const A=C.git_metadata["trees/"+a],B=C.git_metadata["trees/"+b];if(!A||!B)throw Error("missing complete tree");const x=new Map(A.tree.map(e=>[e.path,e])),y=new Map(B.tree.map(e=>[e.path,e]));for(const n of [...new Set([...x.keys(),...y.keys()])].sort()){const u=x.get(n),v=y.get(n),p=path+n;if(u?.sha===v?.sha)continue;if(u?.type==="tree"&&v?.type==="tree")diff(u.sha,v.sha,p+"/",out);else if(!u&&v?.type==="tree")walk(v.sha,p+"/","added",out);else if(u?.type==="tree"&&!v)walk(u.sha,p+"/","removed",out);else out.push({path:p,status:!u?"added":!v?"removed":"modified",before:u||null,after:v||null});}return out;}
 function walk(sha,p,status,out){const T=C.git_metadata["trees/"+sha];if(!T)throw Error("missing subtree");for(const e of T.tree)if(e.type==="tree")walk(e.sha,p+e.path+"/",status,out);else out.push({path:p+e.path,status,before:status==="removed"?e:null,after:status==="added"?e:null});}
 const cm=C.git_metadata["commits/"+core],fm=C.git_metadata["commits/"+final],pm=C.git_metadata["commits/63ce217e948b0915f71ee0118f9d824f11e0733c"];
 add("actual combined source core",C.core===core&&cm.sha===core&&cm.tree.sha==="b6e4598ca7afdb026dc8c017f540d44017f929e8");
 add("actual source sole parent",equal(cm.parents.map(x=>x.sha),[pm.sha]));
 add("actual completed author seal",C.author_final===final&&fm.sha===final&&fm.tree.sha==="d0f799e337b515612f878b752637d914288374e8");
 add("actual seal sole source-core parent",equal(fm.parents.map(x=>x.sha),[core]));
 const cd=diff(pm.tree.sha,cm.tree.sha),fd=diff(cm.tree.sha,fm.tree.sha);
 add("complete actual core delta",equal(cd,C.core_delta)&&cd.length===32&&cd.every(x=>x.status==="added"));
 add("exact source31 plus unchanged104 receipt",cd.filter(x=>x.path.startsWith(prefix+"/")).length===31&&cd.filter(x=>!x.path.startsWith(prefix+"/")).length===1&&cd.find(x=>!x.path.startsWith(prefix+"/")).path===I.carry104.receipt_path);
 add("complete actual seal delta",equal(fd,C.final_delta)&&fd.length===7);
 add("seal three modifications and four additions",fd.filter(x=>x.status==="modified").length===3&&fd.filter(x=>x.status==="added").length===4);
 add("seal contains documentary paths only",fd.every(x=>x.path.startsWith(prefix+"/")&&!x.path.includes("/sources/")&&!x.path.includes("/inputs/")&&!x.path.endsWith(".js")));
 for(const [name,text]of Object.entries(F)){const b=C.core_path_bindings[name],p=H(text);add("whole core body "+name,p.git_blob===b.entry.sha&&p.bytes===b.entry.size);add("actual core path "+name,b.commit===core&&b.path===prefix+"/"+name&&bound(b));}
 for(const [name,text]of Object.entries(FF)){const b=C.final_path_bindings[name],p=H(text);add("whole final body "+name,p.git_blob===b.entry.sha&&p.bytes===b.entry.size);add("actual final path "+name,b.commit===final&&b.path===prefix+"/"+name&&bound(b));}
 add("complete saved source equals actual",I.source===S&&pin(H(S),I.source_pin)&&H(S).git_blob==="7bb760e82e89db651ffbe588a926b455af30d8f8");
 add("complete saved audit equals actual",I.audit===A&&pin(H(A),I.audit_pin)&&H(A).git_blob==="aa856c8c30bbc0bd1abb855e1d8088577ec5341e");
 for(const p of M.parts)add("input part "+p.index,pin(H(F[p.path]),p));
 add("ten parts complete joined input",M.parts.length===10&&pin(H(M.parts.map(p=>F[p.path]).join("")),M.concatenated)&&M.concatenated.bytes===788820);
 const D=declarations(S),by=Object.fromEntries(D.map(x=>[x.name,x])),publics=D.filter(x=>!x.private),pub=publics[0],fqn=I.module+"."+pub.name;
 add("twenty declarations nineteen private",D.length===20&&D.filter(x=>x.private).length===19);
 add("one exact public endpoint",publics.length===1&&pub.name==="actual196_ten_seventeen_thirteen_impossible"&&fqn===I.endpoint);
 const callers=["k","W","d","hcanon","h0","h1","h2"];
 add("all seven complete callers",equal(args(pub.raw),callers));
 add("all-times canonical caller",pub.raw===I.raw_public_type&&!pub.raw.includes("0 <")&&!pub.raw.includes("≤")&&pub.raw.includes("Canonical (orbit 196 k) d W"));
 add("all exact current coefficients",["columnSum d W 0 = 10","columnSum d W 1 = 17","columnSum d W 2 = 13"].every(t=>pub.raw.includes(t))&&pub.raw.trim().endsWith(": False"));
 add("raw182 trimmed176",H(pub.raw).bytes===182&&H(pub.raw.trim()).bytes===176);
 const example=A.indexOf("example\n"),assign=A.indexOf(":=",example),print=A.indexOf("\n#print axioms",assign),auditRaw=A.slice(example+"example".length,assign),auditBody=A.slice(assign+2,print).trim();
 add("sole full audit example",(A.match(/^example$/gm)||[]).length===1&&auditRaw===pub.raw);
 add("exact public audit application",auditBody===fqn+" "+callers.join(" "));
 const imports=["P196.Foundations.LychrelDigitSums","P196.Direct196Overflow.ZeroGapASecondActual","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"];
 add("exact direct provider imports",equal([...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),imports));
 add("audit imports only current module",equal([...A.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[I.module]));
 for(const [label,text]of [["source",S],["audit",A]]){add(label+" standalone namespace opens",/^open DecimalDigits FoldedDecimal Lychrel196$/m.test(text));add(label+" strict implicit option",/^set_option autoImplicit false$/m.test(text));add(label+" synchronous elaboration",/^set_option Elab.async false$/m.test(text));add(label+" complete axiom command",text.includes("#print axioms "+fqn));add(label+" no admission or evaluator",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(text));add(label+" no linter suppression",!/set_option\s+linter\./.test(text));}
 for(const d of D)add("balanced complete type "+d.name,balanced(d.raw));
 add("balanced imported audit type",balanced(auditRaw));
 const R=JSON.parse(F["REUSE_AND_DEPENDENCY_BINDINGS.json"]),root=declarations(I.root104.source),accepted=declarations(I.accepted_reuse_sources.up_to_eight_source.body);
 add("fourteen literal private bodies",R.reused.length===14&&R.literal_private_count===14&&R.accepted_literal_count===3&&R.reviewed_pending_literal_count===11);
 for(const x of R.reused){const origin=x.origin===I.root104.core?root:accepted,donor=origin.find(d=>d.name===x.name);add("literal exact donor "+x.name,by[x.name].private&&donor?.whole===by[x.name].whole&&x.whole===by[x.name].whole);add("whole donor digest "+x.name,pin(H(by[x.name].whole),x.pin));}
 add("NgCell exact accepted interface",by.NgCell.whole===accepted.find(x=>x.name==="NgCell").whole);
 add("GrowingHead exact accepted interface",by.GrowingHead.whole===accepted.find(x=>x.name==="GrowingHead").whole);
 const partial=I.partial_source.slice(I.partial_source.indexOf("private theorem ten_seventeen_thirteen_predecessor"),I.partial_source.lastIndexOf("\nend "));
 add("Root partial first edge exact",by.ten_seventeen_thirteen_predecessor.whole.trimEnd()===partial.trimEnd()&&pin(H(I.partial_source),I.partial.source_pin));
 add("partial draft remains uncommitted",JSON.parse(F["SOURCE_PUBLICATION.json"]).partial_source_commit===null);
 function externalBody(key){if(I.accepted_reuse_sources[key])return I.accepted_reuse_sources[key].body;if(I.external_public_sources[key])return I.external_public_sources[key].body;if(key==="root104_source")return I.root104.source;if(key==="root104_genuine")return C.external_reads[key].body;if(key==="received104_receipt")return I.carry104.receipt_text;throw Error("unknown external");}
 for(const [key,x]of Object.entries(C.external_reads)){const text=externalBody(key);add("external whole text "+key,pin(H(text),x.pin)&&H(text).git_blob===x.binding.entry.sha);add("external actual path "+key,bound(x.binding));}
 const prior=JSON.parse(C.external_reads.root104_genuine.body);
 add("pending104 current genuine identity",prior.reviewed_commit===I.root104.core&&prior.native_acceptance===false&&prior.checks_failed===0&&prior.source.git_blob_sha1===H(I.root104.source).git_blob);
 add("pending104 no public import or application",!imports.includes("P196.Actual196NongrowthAdjacency.TenEightFourObstruction")&&!S.includes("actual196_ten_eight_four_impossible"));
 const ar=I.accepted_selected_records.eight,receipt=JSON.parse(I.accepted_reuse_sources.up_to_eight_acceptance.body),ap=H(I.accepted_reuse_sources.up_to_eight_source.body);
 add("accepted donor exact saved result membership",receipt.accepted.some(x=>equal(x,ar)));
 add("accepted donor exact source",ar.source_bytes===ap.bytes&&ar.source_sha256===ap.sha256&&ar.status==="STANDALONE_ACCEPTED_MODULE");
 add("accepted donor three actual stages",ar.stage_receipts.length===3&&ar.stage_receipts.every(x=>x.status==="PASS"));
 add("donor source and original packet distinguished",I.accepted_reuse_sources.up_to_eight_source.commit==="6b0b4a4439178ba4190c0782775642826a16fed9"&&ar.original_source_packet_commit==="4a58c954f3fcb80d7365d97f8240b01b2bebf831");
 const gd=declarations(I.external_public_sources.global_source.body).find(x=>x.name==="actual196_outer_one_tail"),pd=declarations(I.external_public_sources.previous_columns_source.body).find(x=>x.name==="previous_columns");
 add("public previous_columns exact callers",equal(args(pd.raw),["t","L","d","ht","hcan"]));
 add("public previous_columns full SAME join",pd.raw.includes("Canonical (orbit 196 (t - 1)) e K")&&pd.raw.includes("nextWidth (columnSum e K) K = L")&&pd.raw.includes("∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i"));
 add("legacy source acceptance matches",I.legacy_previous_columns_acceptance.current_carrier_row.acceptance_kind==="LEGACY_ORIGINAL_ACCEPTED"&&I.legacy_previous_columns_acceptance.current_carrier_row.source.sha256===H(I.external_public_sources.previous_columns_source.body).sha256);
 add("Global exact callers no positive time or width guard",equal(args(gd.raw),["t","d","W","hc","hzero"])&&!gd.raw.includes("0 < t")&&!gd.raw.includes("≤ W"));
 add("Global exact positive second projection",gd.raw.includes("(0 < columnSum d W 1 →")&&gd.raw.includes("columnSum d W 1 ≤ columnSum d W 2 + 2"));
 const ga=JSON.parse(I.external_public_sources.global_acceptance.body),gp=H(I.external_public_sources.global_source.body);
 add("Global source acceptance exact",ga.source_bytes===gp.bytes&&ga.source_sha256===gp.sha256&&ga.status==="STANDALONE_ACCEPTED_MODULE");
 add("Global three stages passed",ga.stage_receipts.length===3&&ga.stage_receipts.every(x=>x.status==="PASS"));
 const fdcl=declarations(I.external_public_sources.foundation.body),find=n=>fdcl.find(x=>x.name===n);
 add("Foundation exact width inequalities",find("numeric196_width_bounds").raw.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7"));
 add("Foundation canonical width uniqueness API",find("decimalLength_of_canonical").raw.includes("decimalLength n = L"));
 add("Foundation symmetry index",find("columnSum_symmetric").raw.includes("columnSum d L i = columnSum d L (L - 1 - i)"));
 add("Foundation canonical admissibility API",find("canonical_admissible").raw.includes("Admissible L (columnSum d L)"));
 const need=(name,label,parts)=>add(label,parts.every(t=>by[name].body.includes(t)));
 need("previous_wide","adapter uses supplied actual row and public API",["previous_columns k W d hk hc","canonical_admissible (orbit 196 (k-1)) r L hr","nextWidth (columnSum r L) L ≤ L+1","exact ⟨r,L,hr,ha,by omega,hwidth,hcols⟩"]);
 need(pub.name,"derive width and three-step clock",["numeric196_width_bounds k","have hWV : W = V","have hW3 : 3 ≤ W","have hW5 : 5 ≤ W","have hk3 : 3 ≤ k"]);
 need(pub.name,"exclude width3 by outer reflection",["W = 3","columnSum_symmetric d W 0","W-1-0 = 2","rw [hi,h0,h2] at hs"]);
 need(pub.name,"exclude width4 by inner reflection",["W = 4","columnSum_symmetric d W 1","W-1-1 = 2","rw [hi,h1,h2] at hs"]);
 for(const [name,next]of [["ten_seventeen_thirteen_predecessor","5 ∧ p 1 = 8 ∧ p 2 = 16"],["five_eight_sixteen_predecessor","2 ∧ p 1 = 14 ∧ p 2 = 7"],["two_fourteen_seven_predecessor","1 ∧ p 1 = 7 ∧ p 2 = 3"]]){add("exact local profile "+name,by[name].raw.includes("3 ≤ L")&&by[name].raw.includes("carry p L = 0 ∧ p 0 = "+next));need(name,"both modes covered "+name,["by_cases hng : carry p L = 0","carry_bounded p L","have hg : carry p L = 1"]);}
 need("ten_seventeen_thirteen_predecessor","first NG correlated cells",["ng_cell p L 0 0 0 10","ng_cell p L 1 0 0 (8+9*1)","ng_cell p L 2 0 1 13","exact ⟨hng,hp0,hp18,by omega⟩"]);
 need("ten_seventeen_thirteen_predecessor","first growth second17 excluded",["growing_head_ten","growing_emission p L 1","growing_s_second (p 1) 1","hhigh hback"]);
 need("five_eight_sixteen_predecessor","middle NG exact full carry cells",["ng_zero_zero _ 5 _ _","carry p (L-1) = 1","ng_zero_one_up_to_eight _ 8 _ _","carry p (L-2) = 0","ng_cell p L 2 1 0 16","exact ⟨hng,hp02,hp114,hp2⟩"]);
 add("new third cell retains both quotient equations",by.ng_one_zero_sixteen.raw.includes("NgCell x 1 0 16 a b")&&by.ng_one_zero_sixteen.raw.includes("x = 7 ∧ a = 0 ∧ b = 1")&&by.ng_one_zero_sixteen.body.includes("rcases hn with"));
 add("new delayed bound exact correlated premises",["(hb : b ≤ 1)","(hc : c ≤ 1)","b = (x+c)/10","8 = (x+1)%10+(14+b)%10","(x+c)%10 ≤ 4"].every(t=>by.growing_five_eight_delayed_bound.raw.includes(t)));
 need("growing_five_eight_delayed_bound","both binary carry alternatives retained",["b = 0 ∨ b = 1","c = 0 ∨ c = 1","rcases hbCases with rfl | rfl","rcases hcCases with rfl | rfl"]);
 need("five_eight_sixteen_predecessor","middle growth SAME quotient and delayed bound",["have hp014 : p 0 = 14","carry p (L-1) = (p 1+carry p (L-2))/10","(p 1) (carry p (L-1)) (carry p (L-2)) hb1 hc2 hback he1"]);
 need("five_eight_sixteen_predecessor","middle growth complete third impossible",["growing_emission p L 2","(p 2+carry p 2)%10+(p 1+carry p (L-2))%10","rw [h2] at he2","(p 2+carry p 2)%10 < 10","False.elim (by omega)"]);
 need("two_fourteen_seven_predecessor","last NG three accepted generic cells",["ng_zero_zero _ 2 _ _","ng_zero_zero _ 14 _ _","ng_zero_zero _ 7 _ _","exact ⟨hng,hp01,hp17,hp23⟩"]);
 need("two_fourteen_seven_predecessor","last growth second14 bounded by11",["have hp011 : p 0 = 11","rw [h1,hp011,hl1] at he1","(11+carry p (L-1))%10 ≤ 2","(p 1+1)%10 < 10","False.elim (by omega)"]);
 for(const [r,w,time,select,join,prev]of [["r","L","k","ten_seventeen_thirteen_predecessor","hcolsR","h"],["s","M","(k-1)","five_eight_sixteen_predecessor","hcolsS","hr"],["u","N","(k-2)","two_fourteen_seven_predecessor","hcolsU","hs"]]){
  need(pub.name,"SAME predecessor selection "+r,["previous_wide "+time+" W",select+" (columnSum "+r+" "+w+")",w+" = W","subst "+w]);
  for(const n of [0,1,2])need(pub.name,"complete actual column join "+join+n,["(("+join+" "+n+" (by omega)).trans "+prev+n+")"]);
 }
 add("exactly three public predecessor selections",(pub.body.match(/previous_wide /g)||[]).length===3);
 need(pub.name,"canonical two nested subtraction rewrites",["(k-1)-1 = k-2","rw [htime2] at hs","(k-2)-1 = k-3","rw [htime3] at hu"]);
 need(pub.name,"same terminal row at possibly zero clock",["(k-3) u W hu hu0","0 < columnSum u W 1","(htail.2.2.2 hpositive).1","rw [hu1,hu2] at hbound"]);
 add("no late table or unrelated branch assumption",!/\b(late_prefix_mem|FwdW3|First228|wordCode|lookupC)\b/.test(S));
 const SH=JSON.parse(F["SAME_HISTORY.json"]);
 add("same-history exact row sequence",equal(SH.edges.map(x=>[x.source_row,x.target_row,x.clock,x.mode,x.prefix]),[["r","d","k-1","NG",[5,8,16]],["s","r","k-2","NG",[2,14,7]],["u","s","k-3","NG",[1,7,3]]]));
 add("same-history all widths identified",equal(SH.width_substitutions,["subst L","subst M","subst N"])&&SH.terminal.positive_terminal_clock_premise===false);
 const api=JSON.parse(FF["API_BINDINGS.json"]),oldapi=JSON.parse(F["API_BINDINGS.json"]);
 add("current API binds actual source and audit",api.source.commit===core&&api.audit.commit===core&&api.source_commit===core&&api.audit_commit===core);
 add("current API exact full/raw type maps",api.raw_public_types[fqn]===pub.raw&&api.raw_expanded_types[fqn]===auditRaw&&api.full_public_types[fqn]===pub.raw.trim()&&api.full_expanded_types[fqn]===auditRaw.trim());
 add("current API seven callers and strict counts",equal(api.argument_order[fqn],callers)&&api.explicit_argument_counts[fqn]===7&&api.full_type_count===1&&api.explicit_imported_types===1);
 add("prior null origins explicitly historical",oldapi.source.commit===null&&oldapi.audit.commit===null&&JSON.parse(FF["CORE_BINDING_DELTA.json"]).prior_null_origins_are_historical===true);
 const bd=JSON.parse(FF["CORE_BINDING_DELTA.json"]);
 for(const x of bd.modifications){add("complete documentary frame "+x.path,x.before===F[x.path]&&x.after===FF[x.path]);add("documentary before/after hashes "+x.path,pin(H(x.before),x.before_pin)&&pin(H(x.after),x.after_pin));}
 add("three whole documentary frames",bd.modifications.length===3&&bd.source_audit_checker_inputs_unchanged===true);
 const Q=JSON.parse(FF["DOCUMENTARY_SEAL_QUALIFICATION.json"]),PR=JSON.parse(FF["PUBLICATION_READBACK.json"]);
 add("actual qualified seal parent",Q.receiving_plan.sole_parent===core&&PR.final_publication.intended_parent===core);
 add("no fictional standalone binding",Q.standalone_binding_commit===null&&PR.binding_commit===null&&Q.standalone_source_pair_commit===null);
 add("three failed binding plans preserved",Q.failed_standalone_binding.attempts.length===3&&PR.binding_failed_publication_requests.length===3);
 add("actual seven-file seal named",Q.exact_delta_from_source_core.modified.length===3&&Q.exact_delta_from_source_core.added.length===4);
 add("current author documentation remains native pending",api.native_acceptance===false&&api.lean_parse_verified===false&&Q.source_status==="UNCOMPILED_NATIVE_PENDING");
 add("135 author checks reproduced separately",C.author_reproduction.checks_passed===135&&C.author_reproduction.checks_failed===0&&equal(C.author_reproduction,JSON.parse(F["AUTHOR_CHECKS.json"])));
 add("no prohibited execution performed",Object.values(C.operations).every(x=>x===0));
 add("review independence disclosed",C.reviewer==="R126"&&C.independence.includes("did not author or edit"));
 return {schema:"p196-r126-ten-seventeen-thirteen-independent-checks-v1",reviewed_commit:core,author_final:final,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,source:H(S),audit:H(A),author_checks_attributed:135,native_acceptance:false,lean_parse_verified:false,scalar_census_runs:0};
}
