function reviewElevenSixEight(i,U,G) {
 const checks=[],c=(name,ok)=>checks.push({name,pass:!!ok});
 const pin=s=>({bytes:U.utf8encode(s).length,sha256:U.sha256(U.utf8encode(s)),git_blob:G(U.utf8encode(s),U)});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const decls=s=>{const m=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)\b/gm)];return Object.fromEntries(m.map((x,n)=>[x[1],s.slice(x.index,m[n+1]?.index??s.indexOf("#print axioms",x.index)).trimEnd()]));};
 const ds=decls(i.source),donor=decls(i.donor),api=i.api,name="actual196_eleven_six_eight_affine_incoming_profile",module="P196.Actual196NongrowthAdjacency.ElevenSixEightAffineIncomingProfile",endpoint=module+"."+name;
 const raw=ds[name].slice(("theorem "+name).length,ds[name].indexOf(":= by"));
 const auditRaw=i.audit.slice(i.audit.indexOf("example")+7,i.audit.indexOf(":= by"));
 const parameters=raw.slice(0,raw.indexOf(" :\n")),callers=[...parameters.matchAll(/\(([A-Za-z][A-Za-z0-9_]*(?:\s+[A-Za-z][A-Za-z0-9_]*)*)\s*:/g)].flatMap(m=>m[1].split(/\s+/));
 const expected={
  source:{bytes:9409,sha256:"50cbe53db1417494165c9993cb0d629cf4eca2f012f06e05c9f5b581a7ffa4c7",git_blob:"20a1f1e74bdff7a275cc310f335e767b353585fe"},
  audit:{bytes:1415,sha256:"9f4666fbd52ae49903769027241da5355a1df99a07602b1ffc679cfd07fc2e66",git_blob:"459a20d2e02ae6afca1d28b04166fce22ae21183"},
  donor:{bytes:15576,sha256:"c566b945255a1050510be5cfa1865af69fb601f24385ec877dc26c268486a0c6",git_blob:"900cc75922e450c89e080d9ee7a34fbbdc0a1367"},
  acceptanceText:{bytes:105744,sha256:"3f1a3135d11fbc31b85a3a6bcb5c2aab38c93bfedfca85125ac793be33318cf3",git_blob:"e9b00434a9dc507aaef74cf56c16a16135bdb89d"}};
 for(const [key,p]of Object.entries(expected))c("whole immutable "+key,eq(pin(i[key]),p));
 c("foundation only",eq(i.source.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
 c("audit imports exact module",eq(i.audit.match(/^import .+$/gm),["import "+module]));
 c("one public endpoint",Object.entries(ds).filter(([k,v])=>!v.startsWith("private ")).map(([k])=>k).join()===name);
 const reused=["NgCell","ng_cell","same_canonical_columns","actual_predecessor","growing_outer_at_most_ten","ng_eleven","ng_affine_six"];
 for(const n of reused)c("literal accepted private declaration "+n,ds[n]===donor[n]);
 c("exactly one new private declaration",eq(Object.keys(ds).filter(n=>n!==name&&!reused.includes(n)),["ng_eleven_six_eight_third"]));
 const accepted=JSON.parse(i.acceptanceText).accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.NineFourteenTenTwoFourthPredecessorProfile");
 c("accepted whole donor binding",accepted.source_sha256===pin(i.donor).sha256&&accepted.source_bytes===pin(i.donor).bytes);
 c("accepted original three stages",accepted.status==="STANDALONE_ACCEPTED_MODULE"&&accepted.stage_receipts.length===3&&accepted.stage_receipts.every(x=>x.status==="PASS"));
 c("accepted donor approved axioms",Object.values(accepted.observed_axioms).flat().every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
 c("literal full1 audit",raw===auditRaw&&raw===api.raw_public_types[endpoint]&&raw===api.raw_expanded_types[endpoint]);
 c("full public and expanded types match",raw.trim()===api.full_public_types[endpoint]&&raw.trim()===api.full_expanded_types[endpoint]);
 c("raw921 trimmed915",pin(raw).bytes===921&&pin(raw.trim()).bytes===915);
 c("exact thirteen caller order",callers.join()==="k,W,b,c,d,hk,hcanon,hW,hb,hc,h0,h1,h2"&&eq(callers,api.argument_order[endpoint]));
 c("direct full thirteen argument application",i.audit.includes("exact "+endpoint+" "+callers.join(" ")));
 c("positive time current canonical caller",parameters.includes("(hk : 0 < k)")&&parameters.includes("Canonical (orbit 196 k) d W"));
 c("width four caller retained",parameters.includes("(hW : 4 ≤ W)"));
 c("both caller bits retained",parameters.includes("(hb : b ≤ 1)")&&parameters.includes("(hc : c ≤ 1)"));
 c("exact supplied current three-column family",parameters.includes("columnSum d W 0 = 11")&&parameters.includes("columnSum d W 1 = 6+9*b")&&parameters.includes("columnSum d W 2 = 8+9*c"));
 c("no added history or fourth-column premise",!parameters.includes("(h3 ")&&callers.length===13&&!parameters.includes("(hprev "));
 c("width at least six derived",raw.includes("6 ≤ W ∧ (W = 6 → b+c = 1)"));
 c("SAME canonical predecessor at k-1",raw.includes("Canonical (orbit 196 (k-1)) r W"));
 c("SAME admissibility nongrowth and width",raw.includes("Admissible W (columnSum r W)")&&raw.includes("carry (columnSum r W) W = 0")&&raw.includes("nextWidth (columnSum r W) W = W"));
 c("complete emitted-column join",raw.includes("∀ i : Nat, i < W →")&&raw.includes("nextColumns (columnSum r W) W i = columnSum d W i"));
 c("complete affine predecessor family",raw.includes("[5,13+4*b,3+10*b+5*c]"));
 c("complete low and reflected carries",raw.includes("= [0,0,1,b]")&&raw.includes("= [0,1,b,1-c]"));
 c("current width-four uses actual reflection",ds[name].includes("columnSum_symmetric d W 1")&&ds[name].includes("rw [hi,h1,h2] at hs"));
 c("current width-five before predecessor helper",ds[name].indexOf("have hW5")<ds[name].indexOf("actual_predecessor k W d hk hcanon hW5"));
 c("both incoming modes considered",ds[name].includes("carry_bounded (columnSum r L) L ha.2.2.1")&&ds[name].includes("by_cases hzero"));
 c("growth excluded by accepted outer bound",ds[name].includes("growing_outer_at_most_ten (columnSum r L) L ha hg")&&ds[name].includes("rw [ht0] at hsmall"));
 c("new third cell keeps four bit cases",ds.ng_eleven_six_eight_third.includes("NgCell x 1 b (8+9*c) a h")&&ds.ng_eleven_six_eight_third.includes("x = 3+10*b+5*c ∧ a = b ∧ h = 1-c")&&ds.ng_eleven_six_eight_third.includes("rcases hbCases with rfl | rfl")&&ds.ng_eleven_six_eight_third.includes("rcases hcCases with rfl | rfl"));
 c("width-five SAME overlap forces c zero",ds[name].includes("have hsame : carry (columnSum r L) 2 = 1-c")&&ds[name].includes("hl2.symm.trans hsame")&&ds[name].includes("have hc0 : c = 0"));
 c("width-five actual odd-center contradiction",ds[name].includes("have hodd : r 2+r 2 = 3+10*b")&&ds[name].includes("[columnSum,reflected,hL5eq,hc0"));
 c("width-six SAME overlap retains complement bits",ds[name].includes("have hsame : carry (columnSum r L) 3 = 1-c")&&ds[name].includes("have hbc : b = 1-c := hl3.symm.trans hsame"));
 c("width transport applies to every conclusion",["hprev","ha","hng","hstep","hcols","hprefix","hlow","hhigh"].every(n=>ds[name].includes("simpa only [hwidth] using "+n)));
 c("no holes custom axiom or native bypass",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|\bsorryAx\b|^axiom\s|^unsafe\s)/m.test(i.source+"\n"+i.audit));
 c("both endpoint axiom audits",i.source.includes("#print axioms "+name)&&i.audit.includes("#print axioms "+endpoint));
 c("no occurrence or global exclusion promoted",!raw.includes("False")&&!raw.includes("∃ k"));
 c("actual pair commit and tree",i.actualPair.sha==="eb13d187e1003631e739c678b3b85e938d3ba06e"&&i.actualPair.tree.sha==="58c3672580e82302a23e57afda4bb44213de0724");
 c("actual amended pair parents retained",eq(i.actualPair.parents.map(x=>x.sha),["416f9c78b6976e5722e781cc091575c4202af316","8a0aa88e312922da7eeee78fc2015700f578f563"]));
 c("actual pair changes exactly two sources",i.pairDelta.changes.length===2&&i.pairDelta.changes.every(x=>x.old===null)&&i.pairDelta.changes.some(x=>x.current.sha===pin(i.source).git_blob)&&i.pairDelta.changes.some(x=>x.current.sha===pin(i.audit).git_blob));
 c("actual docs sole pair parent",eq(i.actualDocs.parents.map(x=>x.sha),[i.actualPair.sha]));
 c("actual final sole documentary parent",eq(i.actualFinal.parents.map(x=>x.sha),[i.actualDocs.sha]));
 c("actual final receipt-only delta",i.finalDelta.changes.length===1&&i.finalDelta.changes[0].path===i.prefix+"/PUBLICATION_READBACK.json"&&i.finalDelta.changes[0].old===null&&i.finalDelta.changes[0].current.sha===pin(i.authorReceiptText).git_blob);
 c("whole author receipt identity",pin(i.authorReceiptText).bytes===124516&&pin(i.authorReceiptText).sha256==="e72226b3a3c0f5d4307b55bab9c29e45bba7a91d8ccb2727dbefe4f8cf7fb3cc");
 const receipt=JSON.parse(i.authorReceiptText);
 c("saved single new scalar diagnostic only",eq(receipt.new_scalar_diagnostic,{executions:1,assignments:304,antecedents:4,failures:0,static_reproducer_invokes_diagnostic:false}));
 c("source reviewer differs from author",i.reviewer!==i.author);
 c("shared mathematical contribution disclosed",i.independence.shared_preliminary_derivation===true&&i.independence.independent_discovery_claimed===false);
 return {schema:"p196-independent-source-api-review-v1",status:checks.every(x=>x.pass)?"SOURCE_API_PASS_NATIVE_PENDING":"SOURCE_API_BLOCKED",reviewed_commit:i.actualPair.sha,module,endpoints:[endpoint],source:{...api.source,...pin(i.source),git_blob_sha1:pin(i.source).git_blob},audit:{...api.audit,...pin(i.audit),git_blob_sha1:pin(i.audit).git_blob},explicit_imported_types:1,full_public_types:{[endpoint]:raw.trim()},full_expanded_types:{[endpoint]:auditRaw.trim()},raw_public_types:{[endpoint]:raw},raw_expanded_types:{[endpoint]:auditRaw},full_expanded_audit_matches_public_type_byte_for_byte:raw===auditRaw,raw_public_and_audit_byte_identical:raw===auditRaw,argument_order:{[endpoint]:callers},explicit_argument_counts:{[endpoint]:callers.length},checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,blockers:checks.filter(x=>!x.pass).map(x=>x.name),source_corrections_requested:[],native_acceptance:false,lean_parse_verified:false,expected_allowed_axioms:["propext","Classical.choice","Quot.sound"],reviewer:i.reviewer,source_author:i.author,independence:i.independence,source_new_scalar_proofs:1,reviewer_new_scalar_diagnostics:0,original_endpoint_requests:0,accepted_proof_reruns:0,original196_status:"UNDECIDED",findings:i.findings};
}
