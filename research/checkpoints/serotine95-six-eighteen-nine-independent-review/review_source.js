function reviewSixEighteen(I,H,parse,U){
 const out=[],C=(name,pass)=>out.push({name,pass:!!pass}),same=U.same,docs=I.author_documents;
 const authored=JSON.parse(docs["AUTHOR_INPUTS.json"].content),api=JSON.parse(docs["API_BINDINGS.json"].content),reuse=JSON.parse(docs["REUSE_AND_DEPENDENCY_BINDINGS.json"].content),assembly=JSON.parse(docs["SOURCE_ASSEMBLY.json"].content);
 const S=I.source.content,A=I.audit.content,ds=parse(S),pub=ds.filter(d=>!d.private),fqn=api.ordered_public_endpoints[0],module=api.module;
 const p=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob||r.git_blob_sha1});
 const authorTree=I.prepared_author_tree_chain.at(-1);
 C("exact immutable paired source identity",I.source.commit===I.identity.pair&&I.audit.commit===I.identity.pair&&I.source_metadata.sha===I.identity.pair);
 C("actual source pair tree and sole parent",I.source_metadata.tree.sha===authored.identity.tree&&same(I.source_metadata.parents.map(x=>x.sha),[I.source_parent_metadata.sha]));
 C("actual source pair exactly two additions",I.actual_tree_deltas.source.files.length===2&&I.actual_tree_deltas.source.files.every(x=>x.status==="added"&&x.path.startsWith(I.identity.prefix+"/sources/")));
 C("prepared author tree exact root and subtree",I.prepared_author_tree_chain[0].sha===I.identity.author_prepared_tree&&authorTree.sha===I.identity.author_subtree);
 for(let n=0;n<3;n++)C("actual prepared tree path link "+n,I.prepared_author_tree_chain[n].tree.some(x=>x.sha===I.prepared_author_tree_chain[n+1].sha&&x.type==="tree"));
 C("exact21 unpublished author additions",I.actual_tree_deltas.prepared_author.files.length===21&&I.actual_tree_deltas.prepared_author.files.every(x=>x.status==="added"&&!x.path.includes("/sources/"))&&Object.keys(docs).length===21);
 for(const [name,r]of Object.entries(docs)){
  const hp=H(r.content),entry=authorTree.tree.find(x=>x.path===name);
  C("whole author body "+name,same(hp,p(r))&&r.complete===true);
  C("actual author tree entry "+name,entry?.type==="blob"&&entry.sha===hp.git_blob&&entry.size===hp.bytes&&r.commit===null);
 }
 const manifest=JSON.parse(docs["AUTHOR_INPUTS_MANIFEST.json"].content);
 C("complete input file manifest pin",same(p(manifest),H(docs["AUTHOR_INPUTS.json"].content))&&manifest.complete_utf8===true);
 for(const [name,r]of Object.entries(authored.records)){
  C("embedded whole record "+name,same(H(r.content),p(r)));
  const m=manifest.records.find(x=>x.name===name);
  C("embedded origin manifest "+name,!!m&&same(p(m),H(r.content))&&m.commit===r.commit&&m.path===r.path);
 }
 for(const [key,r]of Object.entries(I.current_donor_reads)){
  const saved=authored.records[key];
  C("independently read donor whole body "+key,r.complete===true&&r.content===saved.content&&same(H(r.content),p(saved)));
  C("independently read donor original origin "+key,r.commit===saved.commit&&r.path===saved.path&&r.api_git_blob===r.git_blob);
 }
 for(const [role,r]of [["source",I.source],["audit",I.audit]]){
  C("actual paired complete "+role,same(H(r.content),p(r))&&r.complete===true&&r.content===authored.records[role].content);
  C("exact API origin "+role,api[role].commit===r.commit&&api[role].path===r.path&&same(p(api[role]),H(r.content))&&api[role].git_blob===api[role].git_blob_sha1);
  C("same actual source tree member "+role,I.actual_tree_deltas.source.files.some(x=>x.path===r.path&&x.after.sha===r.git_blob&&x.after.size===r.bytes));
 }
 C("twelve declarations and eleven private",ds.length===12&&ds.filter(x=>x.private).length===11);
 C("one exact full endpoint",pub.length===1&&module+"."+pub[0].name===fqn&&fqn==="P196.Actual196NongrowthAdjacency.SixEighteenNineIncomingProfile.actual196_six_eighteen_nine_incoming_profile");
 C("Foundation-only source import",same(S.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
 C("only selected module imported by audit",same(A.match(/^import .+$/gm),["import "+module]));
 C("source namespace opening and closing",same(S.match(/^namespace .+$/gm),["namespace "+module])&&S.endsWith("end "+module+"\n"));
 for(const [name,text]of [["source",S],["audit",A]]){
  const before=name==="audit"?text.indexOf("example"):text.indexOf("private def");
  C("namespace opens precede declarations "+name,text.indexOf("open DecimalDigits FoldedDecimal Lychrel196")>0&&text.indexOf("open DecimalDigits FoldedDecimal Lychrel196")<before);
  C("strict autoImplicit before declarations "+name,text.indexOf("set_option autoImplicit false")>0&&text.indexOf("set_option autoImplicit false")<before);
  C("strict async before declarations "+name,text.indexOf("set_option Elab.async false")>0&&text.indexOf("set_option Elab.async false")<before);
  C("no proof escape "+name,!/\b(sorry|sorryAx|admit|unsafe|native_decide)\b|^\s*(?:private\s+)?axiom\s/m.test(text));
  C("one complete full axiom print "+name,same(text.match(/^#print axioms .+$/gm),["#print axioms "+fqn]));
 }
 C("source recursion and heartbeat options",S.includes("set_option maxRecDepth 100000")&&S.includes("set_option maxHeartbeats 4000000"));
 const full=U.fullAudit(S,A,module,parse);
 C("one complete audit example",full.length===1&&(A.match(/^example\b/gm)||[]).length===1);
 const z=full[0],raw=z.raw_public_type,araw=z.raw_audit_type;
 C("literal raw source audit equality",raw===araw);
 C("raw862 trimmed856 exact",H(raw).bytes===862&&H(raw.trim()).bytes===856);
 C("exact full9 caller order",same(z.arguments,["k","W","d","hk","hcanon","hW","h0","h1","h2"]));
 C("complete direct-term audit application",z.application===fqn+" "+z.arguments.join(" "));
 for(const name of ["raw_public_types","raw_expanded_types"])C("complete documentary "+name,api[name][fqn]===raw);
 for(const name of ["full_public_types","full_expanded_types"])C("complete documentary "+name,api[name][fqn]===raw.trim());
 C("API caller count and order",api.public_argument_counts[fqn]===9&&same(api.argument_order[fqn],z.arguments));
 C("literal binding intervals and exact lengths",api.bindings.length===1&&api.bindings[0].source_type_raw===raw&&api.bindings[0].audit_type_raw===araw&&api.bindings[0].type_raw_bytes===862&&api.bindings[0].type_trimmed_bytes===856);
 C("complete native equality flags",api.full_expanded_audit_matches_public_type_byte_for_byte===true&&api.raw_public_and_audit_byte_identical===true);
 const stack=[],closing={")":"(","]":"[","}":"{"};let ok=true;for(const c of raw){if("([{".includes(c))stack.push(c);else if(closing[c]&&stack.pop()!==closing[c])ok=false;}
 C("all public-type delimiters balanced",ok&&stack.length===0);
 C("ten accepted literal donors exact order",reuse.literal_private_count===10&&reuse.donors.length===10&&same(reuse.donors.map(x=>x.name),ds.slice(0,10).map(x=>x.name)));
 for(const d of reuse.donors){
  const origin=Object.values(authored.records).find(r=>r.commit===d.origin.commit&&r.path===d.origin.path),prior=origin&&parse(origin.content).find(x=>x.name===d.name),current=ds.find(x=>x.name===d.name);
  C("literal original and current donor "+d.name,!!prior&&prior.text===d.text&&current?.text===d.text&&current.private===true);
  C("complete donor body pin "+d.name,same(H(d.text),p(d)));
  C("complete donor source pin "+d.name,!!origin&&same(H(origin.content),p(d.whole_source_pin)));
  C("accepted reuse and no import "+d.name,d.native_accepted===true&&d.imported_module===false);
 }
 for(const [label,m]of Object.entries(reuse.accepted_modules)){
  const sr=Object.values(authored.records).find(x=>x.commit===m.origin.commit&&x.path===m.origin.path),rr=Object.values(authored.records).find(x=>x.commit===m.acceptance_origin.commit&&x.path===m.acceptance_origin.path),result=JSON.parse(rr.content),record=result.accepted.find(x=>x.module===m.module);
  C("complete saved accepted record "+label,!!record&&same(record,m.record));
  C("accepted source identity "+label,record.source_bytes===sr.bytes&&record.source_sha256===sr.sha256&&same(H(sr.content),p(m.pin)));
  C("actual saved receipt origin pin "+label,same(H(rr.content),p(m.acceptance_pin)));
  C("three accepted native stages "+label,record.status==="STANDALONE_ACCEPTED_MODULE"&&record.stage_receipts.length===3&&record.stage_receipts.every(x=>x.status==="PASS"));
  C("accepted observed axiom sets "+label,Object.values(record.observed_axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
 }
 C("exact whole assembled source",assembly.segments.map(x=>x.text).join("")===S&&same(assembly.whole_source,H(S))&&same(assembly.whole_audit,H(A)));
 C("only profile and public wrapper new",same(ds.slice(10).map(x=>x.name),["admissible_six_eighteen_nine_profile","actual196_six_eighteen_nine_incoming_profile"]));
 for(const d of assembly.declarations){const current=ds.find(x=>x.name===d.name);C("complete assembled declaration "+d.name,!!current&&current.private===d.private&&current.kind===d.kind&&same(H(current.text),p(d)));}
 const F=authored.records.foundation.content,fb=JSON.parse(docs["FOUNDATION_API_BINDINGS.json"].content);
 C("whole retained Foundation exact",same(H(F),I.foundation_retained_pin)&&I.foundation_retained_pin.bytes===218799&&I.foundation_retained_pin.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&I.foundation_retained_pin.sha256==="ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57");
 C("Foundation commit qualification explicit",authored.records.foundation.commit===null&&fb.source.current_commit===null&&I.publication_qualification.foundation.commit===null);
 for(const r of fb.interfaces)C("actual Foundation complete interface "+r.name,r.matches.length>0&&r.matches.every(x=>F.includes(x.text)&&x.text.includes(x.raw_type)));
 const local=ds.find(x=>x.name==="admissible_six_eighteen_nine_profile").text,wrapper=pub[0].text;
 C("local width3 permits all three cell indices",ds.find(x=>x.name==="admissible_six_eighteen_nine_profile").raw_type.includes("(hL : 3 ≤ L)"));
 C("total carry bit chooses NG or G",local.includes("carry_bounded p L ha.2.2.1 L (Nat.le_refl L)")&&local.includes("have hg : carry p L = 1"));
 C("growth eliminated by existing second bound",local.includes("growing_small_second_bound p L 6 ha")&&local.includes("(by omega) (by decide) (by decide) hg h0"));
 C("all three existing NG rules linked in order",(local.match(/:= ng_zero_zero/g)||[]).length===3&&local.includes("ng_cell p L 0 0 0 6")&&local.includes("ng_cell p L 1 0 0 18")&&local.includes("ng_cell p L 2 0 0 9"));
 C("NG cell1 consumes first carry cuts",local.includes("hng hl1 hh1 h1"));
 C("NG cell2 consumes second carry cuts",local.includes("hng hl2 hh2 h2"));
 for(const [n,value]of [[0,3],[1,9],[2,4]])C("typed predecessor column "+n,local.includes("change p "+n+" = "+value+" at hp"+n));
 for(const n of [1,2,3])C("typed low carry "+n,local.includes("change carry p "+n+" = 0 at hl"+n));
 for(const [n,value]of [[1,0],[2,0],[3,1]])C("typed reflected carry "+n,local.includes("change carry p (L-"+n+") = "+value+" at hh"+n));
 C("complete local tuple correlation",local.includes("exact ⟨hng,hp0,hp1,hp2,hl1,hl2,hl3,hh1,hh2,hh3⟩"));
 C("W4 excluded before predecessor call",wrapper.indexOf("have hW5")<wrapper.indexOf("actual_predecessor k W d hk hcanon hW5")&&wrapper.includes("columnSum_symmetric d W 1")&&wrapper.includes("rw [hi,h1,h2] at hs"));
 C("exact positive actual predecessor invocation",(wrapper.match(/actual_predecessor k W d hk hcanon hW5/g)||[]).length===1);
 C("same canonical row applied locally",wrapper.includes("(columnSum r L) L ha (by omega)"));
 for(const n of [0,1,2])C("same emitted current column "+n,wrapper.includes("((hcols "+n+" (by omega)).trans h"+n+")"));
 C("NG nextWidth gives same width without subst",wrapper.includes("have hLW : L = W")&&wrapper.includes("simpa only [nextWidth,if_pos hng] using hwidth")&&!/\bsubst\b/.test(wrapper));
 C("L5 uses typed low2/reflected3 collision",wrapper.includes("have hsame : carry (columnSum r L) 2 = 1")&&wrapper.includes("simpa only [hfive,Nat.reduceSub] using hh3")&&wrapper.includes("hl2.symm.trans hsame"));
 C("L6 uses typed low3/reflected3 collision",wrapper.includes("have hsame : carry (columnSum r L) 3 = 1")&&wrapper.includes("simpa only [hsix,Nat.reduceSub] using hh3")&&wrapper.includes("hl3.symm.trans hsame"));
 C("both numeric equality contradictions explicitly eliminated",(wrapper.match(/have hbad : \(0 : Nat\) = 1/g)||[]).length===2&&(wrapper.match(/cases hbad/g)||[]).length===2);
 C("width7 bounds after collisions",wrapper.includes("have hL7 : 7 ≤ L := by omega")&&wrapper.includes("have hW7 : 7 ≤ W := by omega"));
 C("complete same witness construction",wrapper.includes("⟨hW7,r,L,hprev,ha,hL7,hLW,hng,hwidth,hcols,?_,?_,?_⟩"));
 for(const [name,text]of Object.entries({clock:"Canonical (orbit 196 (k-1)) r L",admissibility:"Admissible L (columnSum r L)",width:"7 ≤ L ∧ L = W",nongrowing:"carry (columnSum r L) L = 0",nextWidth:"nextWidth (columnSum r L) L = W",whole_join:"nextColumns (columnSum r L) L i = columnSum d W i",prefix:"= [3,9,4]",low:"= [0,0,0,0]",reflected:"= [0,0,0,1]"}))C("complete conclusion retains "+name,raw.includes(text));
 C("caller exactly positive k and W4",raw.includes("(hk : 0 < k)")&&raw.includes("(hW : 4 ≤ W)")&&!/\(h3\s*:/.test(raw));
 C("no assumed phase or fourth-column history",!S.includes("import P196.Phase")&&!raw.includes("First228")&&!raw.includes("Accept")&&!raw.includes("carry (columnSum d W)"));
 C("necessary profile only",!raw.includes(": False")&&!raw.includes("∃ k"));
 C("no new scalar or accepted proof reexecution",reuse.new_scalar_proofs===0&&reuse.new_scalar_diagnostics===0&&authored.authority.accepted_proof_replays===0);
 C("candidate native still pending",api.native_acceptance===false&&api.genuine_review===null&&JSON.parse(docs["AUTHOR_SCOPE.json"].content).native_acceptance===false);
 C("author152 distinct attributed static result",JSON.parse(docs["AUTHOR_CHECKS.json"].content).checks_passed===152&&JSON.parse(docs["AUTHOR_CHECKS.json"].content).checks_failed===0&&I.publication_qualification.author_claims.rerun_by_current_reviewer===false);
 C("prior discovery and donor authorship disclosed",reuse.contribution.includes("Root suggested")&&reuse.contribution.includes("R126 previously authored"));
 C("unpublished author identity not fabricated",I.identity.author_commit===null&&I.identity.author_final===null&&I.publication_qualification.original_author_document_plan.standalone_commit===null&&I.publication_qualification.failed_standalone_plans.length===2);
 return {schema:"p196-six-eighteen-nine-independent-checks-v1",checks:out,checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,full_public_types:{[fqn]:raw.trim()},full_expanded_types:{[fqn]:araw.trim()},raw_public_types:{[fqn]:raw},raw_expanded_types:{[fqn]:araw},argument_order:{[fqn]:z.arguments},explicit_argument_counts:{[fqn]:z.arguments.length}};
}
