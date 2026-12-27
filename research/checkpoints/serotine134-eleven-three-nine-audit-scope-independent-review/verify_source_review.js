function reviewElevenAuditScope(I,H,P){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),add=(name,pass)=>checks.push({name,pass:!!pass});
 const pin=(text,p)=>{const q=H(text);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===(p.git_blob??p.git_blob_sha1);};
 const src=I.source.content,oldSrc=I.old_source.content,aud=I.audit.content,oldAud=I.old_audit.content;
 const ds=P.declarations(src),oldDs=P.declarations(oldSrc),pub=ds.find(d=>!d.private&&d.kind==="theorem");
 const ex=P.auditExamples(aud),oldEx=P.auditExamples(oldAud),ep=I.endpoint,args=["k","W","d","hk","hcanon","hW","h0","h1","h2"];
 const anchor="import P196.Actual196NongrowthAdjacency.ElevenThreeNineIncomingProfile\n\n";
 const preamble="open DecimalDigits FoldedDecimal Lychrel196\nset_option autoImplicit false\nset_option Elab.async false\n\n";
 add("current pair exact",I.pair==="a87b2dac7fb5a76578b00ad4d8c4eab2a7675894");
 add("source current origin",I.source.commit===I.pair);
 add("audit current origin",I.audit.commit===I.pair);
 add("complete source current pin",pin(src,I.source.pin)&&I.source.pin.git_blob==="9e94377b63ff5996428791eaa729c383a7f21692"&&I.source.pin.bytes===9027);
 add("complete audit current pin",pin(aud,I.audit.pin)&&I.audit.pin.git_blob==="0cc15a534b31ddedc429bfddbaea3dea59996e34"&&I.audit.pin.bytes===1279);
 add("old source complete pin",pin(oldSrc,I.old_source.pin));
 add("old audit complete pin",pin(oldAud,I.old_audit.pin)&&I.old_audit.pin.bytes===1176);
 add("complete mathematical source unchanged",src===oldSrc);
 add("exact audit byte delta103",H(aud).bytes-H(oldAud).bytes===103&&H(preamble).bytes===103);
 add("old insertion anchor unique",oldAud.split(anchor).length===2);
 add("new insertion anchor unique",aud.split(anchor+preamble).length===2);
 add("whole forward audit replacement exact",oldAud.replace(anchor,anchor+preamble)===aud);
 add("whole inverse audit replacement exact",aud.replace(anchor+preamble,anchor)===oldAud);
 add("complete saved audit forward frame",I.audit_delta.before_anchor===anchor&&I.audit_delta.after_anchor===anchor+preamble&&I.audit_delta.before_full===oldAud&&I.audit_delta.after_full===aud);
 add("old importer-scope omission retained",!/^open DecimalDigits FoldedDecimal Lychrel196$/m.test(oldAud));
 add("current importer scopes explicit",/^open DecimalDigits FoldedDecimal Lychrel196$/m.test(aud));
 add("strict autoImplicit false explicit",/^set_option autoImplicit false$/m.test(aud));
 add("synchronous elaboration explicit",/^set_option Elab.async false$/m.test(aud));
 add("scope precedes imported example",aud.indexOf("open DecimalDigits")<aud.indexOf("\nexample"));
 add("scope precedes axiom request",aud.indexOf("open DecimalDigits")<aud.indexOf("#print axioms"));
 add("one unchanged source import",eq(aud.match(/^import .+$/gm),["import P196.Actual196NongrowthAdjacency.ElevenThreeNineIncomingProfile"]));
 add("only intended two audit options",eq(aud.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]));
 add("no axiom or tactic bypass",!/\bsorry\b|\badmit\b|\bnative_decide\b|(?:^|\n)\s*(?:private\s+)?axiom\b|set_option\s+(?:linter|warningAsError)/m.test(aud));
 add("all nine source declarations preserved",ds.length===9&&oldDs.length===9);
 for(let i=0;i<ds.length;i++){
  add("unchanged full source declaration "+ds[i].name,ds[i].whole===oldDs[i].whole);
  add("unchanged declaration type "+ds[i].name,ds[i].raw_type===oldDs[i].raw_type);
 }
 add("eight private declarations retained",ds.filter(x=>x.private).length===8);
 add("one public endpoint retained",ds.filter(x=>!x.private&&x.kind==="theorem").length===1&&pub.name==="actual196_eleven_three_nine_incoming_profile");
 add("one old and new audit example",ex.length===1&&oldEx.length===1);
 add("current raw audit equals public type",ex[0].raw_type===pub.raw_type);
 add("old and current raw audit equality",ex[0].raw_type===oldEx[0].raw_type);
 add("full raw833 and trim827",H(pub.raw_type).bytes===833&&H(pub.raw_type.trim()).bytes===827);
 add("exact nine source callers",eq(P.explicitArguments(pub.raw_type),args));
 add("exact nine current audit callers",eq(P.explicitArguments(ex[0].raw_type),args));
 add("complete audit proof application unchanged",ex[0].body===oldEx[0].body);
 add("current audit applies fully qualified theorem",ex[0].body.trim()===ep+" "+args.join(" "));
 add("single unchanged axiom request",eq(aud.match(/^#print axioms .+$/gm),["#print axioms "+ep])&&eq(aud.match(/^#print axioms .+$/gm),oldAud.match(/^#print axioms .+$/gm)));
 const raw=pub.raw_type;
 ["7 ≤ W","Canonical (orbit 196 (k-1)) r W","Admissible W (columnSum r W)","carry (columnSum r W) W = 0","nextWidth (columnSum r W) W = W","nextColumns (columnSum r W) W i = columnSum d W i","= [5,11,14]","= [0,0,1,1]","= [0,1,1,0]"].forEach((text,i)=>add("retained SAME conclusion "+i,raw.includes(text)));
 const api=I.api;
 add("current API paired commit",api.paired_source_commit===I.pair);
 add("current API source and audit origins",api.source.commit===I.pair&&api.audit.commit===I.pair);
 add("current API source identity",pin(src,api.source)&&api.source.path===I.source.path);
 add("current API audit identity",pin(aud,api.audit)&&api.audit.path===I.audit.path);
 add("current API full1",api.full_type_count===1&&api.explicit_imported_types===1&&eq(api.endpoints,[ep]));
 add("current API raw source map",eq(api.raw_public_types,{[ep]:raw}));
 add("current API raw audit map",eq(api.raw_expanded_types,{[ep]:ex[0].raw_type}));
 add("current API complete trimmed maps",eq(api.full_public_types,{[ep]:raw.trim()})&&eq(api.full_expanded_types,{[ep]:raw.trim()}));
 add("current API caller maps",eq(api.argument_order,{[ep]:args})&&eq(api.explicit_argument_counts,{[ep]:9}));
 add("current API raw and trimmed pins",pin(raw,api.raw_type_pin)&&pin(raw.trim(),api.trimmed_type_pin));
 add("current API native and parsing pending",api.native_acceptance===false&&api.lean_parse_verified===false);
 add("baseline report actual identity",pin(I.baseline_report.content,I.baseline_report.pin)&&I.baseline_report.commit==="8d75f1dcd92a2597a8575163f01cd3113d12d94f");
 const br=JSON.parse(I.baseline_report.content);
 add("baseline report binds unchanged source",br.source.sha256===I.source.pin.sha256&&br.source.git_blob_sha1===I.source.pin.git_blob);
 add("baseline report binds old audit only",br.audit.sha256===I.old_audit.pin.sha256&&br.audit.sha256!==I.audit.pin.sha256);
 add("baseline source proof remains native pending",br.native_acceptance===false&&br.lean_parse_verified===false);
 add("historical192 and48 not rerun",br.checks_passed===192&&br.report_contract_checks.passed===48&&I.historical_checks_rerun===false);
 add("historical importer-scope failure acknowledged",I.historical_blocker.missing_required_open===true&&I.historical_blocker.unqualified_canonical===true&&I.historical_blocker.unqualified_orbit===true);
 add("Foundation whole source identity",pin(I.foundation.content,I.foundation.pin)&&I.foundation.pin.sha256==="ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57");
 const expected={orbit:"Lychrel196",Canonical:"DecimalDigits",columnSum:"DecimalDigits",carry:"DecimalDigits",Admissible:"FoldedDecimal",nextWidth:"FoldedDecimal",nextColumns:"FoldedDecimal"};
 for(const [symbol,namespace]of Object.entries(expected))add("actual Foundation declaration scope "+symbol,I.foundation_scope.bindings.some(x=>x.symbol===symbol&&x.namespace===namespace&&I.foundation.content.split("\n")[x.line_number-1]===x.declaration_line));
 add("actual pair metadata",I.pair_metadata.sha===I.pair);
 add("actual sole old author-final parent",I.pair_metadata.parents.length===1&&I.pair_metadata.parents[0].sha===I.original_author_final);
 add("five complete changed tree levels",I.tree_path_checks.length===5&&I.tree_path_checks.every(x=>x.exact_one_expected_change));
 add("audit sole actual path modification",I.actual_exact_delta.sole_modified_path===I.audit.path&&I.actual_exact_delta.other_paths_unchanged===true);
 add("current directory exact source",I.source_directory.some(f=>f.path===I.source.path&&f.sha===I.source.pin.git_blob&&f.size===I.source.pin.bytes));
 add("current directory exact audit",I.source_directory.some(f=>f.path===I.audit.path&&f.sha===I.audit.pin.git_blob&&f.size===I.audit.pin.bytes));
 for(const f of I.author_documents)add("complete author repair file "+f.name,pin(f.content,f.pin));

 const pathNames=["research","checkpoints","serotine126-eleven-three-nine-incoming","sources","ImportedAudit.lean.txt"];
 for(let i=0;i<5;i++){
  const b=I.baseline_tree_chain[i],a=I.current_tree_chain[i],bm=new Map(b.tree.map(x=>[x.path,x])),am=new Map(a.tree.map(x=>[x.path,x]));
  const diff=[...new Set([...bm.keys(),...am.keys()])].filter(k=>{const x=bm.get(k),y=am.get(k);return !x||!y||x.sha!==y.sha||x.type!==y.type||x.mode!==y.mode;});
  add("independent whole tree difference "+i,!a.truncated&&!b.truncated&&diff.length===1&&diff[0]===pathNames[i]);
  add("current tree chain parent binding "+i,i===0?a.sha===I.pair_metadata.tree.sha:I.current_tree_chain[i-1].tree.some(x=>x.path===pathNames[i-1]&&x.sha===a.sha));
 }
 add("actual source documentary parent",I.docs_metadata.parents.length===1&&I.docs_metadata.parents[0].sha===I.pair);
 add("actual23 documentary changes",I.docs_actual_delta.length===23&&I.docs_actual_delta.every(x=>!x.path.includes("/sources/")));
 add("actual final sole documentary parent",I.author_final_metadata.parents.length===1&&I.author_final_metadata.parents[0].sha===I.docs);
 add("actual final receipt-only addition",I.author_final_delta.files.length===1&&I.author_final_delta.files[0].status==="added"&&I.author_final_delta.files[0].filename===I.prefix+"/audit-scope-repair/PUBLICATION_READBACK.json");
 add("author118 targeted checks attributed",I.author_checks.checks_passed===118&&I.author_checks.checks_failed===0);
 const joined=I.author_manifest.ordered_parts.map(p=>I.author_documents.find(f=>f.name==="audit-scope-repair/"+p.path).content).join("");
 add("whole saved author inputs reconstruction",pin(joined,I.author_manifest.concatenated_json));
 add("author finding is static not native",I.author_finding.finding.observed_native_failure===false&&I.author_finding.finding.old_native_activation===false);
 add("prior scope review qualification explicit",I.author_finding.prior_review_qualification==="HISTORICAL_SOURCE_API_REVIEW_NOT_LEAN_PARSE_EVIDENCE_FOR_OLD_AUDIT");
 add("author repair exact full forward inverse",I.author_repair_delta.full_before===oldAud&&I.author_repair_delta.full_after===aud&&I.author_repair_delta.inserted_text===preamble);
 add("four full documentary frames",I.doc_frames.length===4);
 for(const f of I.doc_frames){
  const old=I.old_documents.find(x=>x.path===f.path),now=I.author_documents.find(x=>x.path===f.path);
  add("documentary before bytes "+f.path,!!old&&old.content===f.before&&pin(f.before,f.before_pin));
  add("documentary after bytes "+f.path,!!now&&now.content===f.after&&pin(f.after,f.after_pin));
 }

 add("repair documentation fully read",I.author_documents.length>0&&I.author_documents.every(f=>f.complete===true));
 add("source scope approval qualified as static",I.native_acceptance===false&&I.lean_parse_verified===false);
 add("all reviewer protected operations zero",Object.values(I.operation_counts).every(x=>x===0));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-independent-audit-repair-source-checks-v1",status:failed.length?"SOURCE_API_STATIC_BLOCKED":"SOURCE_API_STATIC_PASS_NATIVE_PENDING",reviewed_commit:I.pair,module:I.module,endpoints:[ep],checks,checks_passed:checks.length-failed.length,checks_failed:failed.length,blockers:failed,full_type_count:1,raw_public_types:{[ep]:raw},raw_expanded_types:{[ep]:ex[0].raw_type},full_public_types:{[ep]:raw.trim()},full_expanded_types:{[ep]:raw.trim()},argument_order:{[ep]:args},explicit_argument_counts:{[ep]:9},native_acceptance:false,lean_parse_verified:false};
}

