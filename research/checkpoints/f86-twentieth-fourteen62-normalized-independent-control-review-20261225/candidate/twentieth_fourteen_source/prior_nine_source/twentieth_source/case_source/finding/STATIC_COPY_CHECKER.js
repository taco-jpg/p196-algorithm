function verifyStaticCaseCopy(files,H) {
  const checks=[]; const add=(id,ok,detail=null)=>checks.push({id,pass:!!ok,detail});
  const parse=p=>JSON.parse(files[p]);
  const bindings=parse("INPUT_BINDINGS.json");
  for(const row of bindings.rows){const body=files[row.file];add("input.present:"+row.file,typeof body==="string");if(typeof body!=="string")continue;const pin=H.fingerprint(body);for(const k of ["bytes","sha256","git_blob_sha1"])add("input."+k+":"+row.file,pin[k]===row[k],{actual:pin[k],expected:row[k]});}
  const source=files["input/case/Source.lean.txt"], old=files["input/case/RetainedEighteenthSource.lean.txt"], supplier=files["input/supplier/Source.lean.txt"];
  const copy=parse("input/case/CURRENT_COPY_BINDINGS.json"), manifest=parse("input/case/SOURCE_MANIFEST.json"), publicTypes=parse("input/case/PUBLIC_TYPES.json"), headers=parse("input/case/DECLARATION_HEADERS.json");
  const spec=parse("input/supplier/REPAIR_SPEC.json"),review=parse("input/supplier/INDEPENDENT_SOURCE_REVIEW.json");
  const currentRaw=parse("input/case/ACTUAL_RAW_COMMIT.json"),supplierRaw=parse("input/supplier/ACTUAL_RAW_COMMIT.json");
  add("case.commit",currentRaw.sha==="f2ae2e4627e477794b2ec427c12f1f6988196b34");add("case.tree",currentRaw.tree.sha==="5b42600d4af92be62772ecabe9b956ec99eae3e7");
  add("case.parent",currentRaw.parents.length===1&&currentRaw.parents[0].sha==="af2ff9ee2aef49bbe4eef73810fe54100f79dae4");
  add("supplier.commit",supplierRaw.sha==="725d5ddd1cad3c1553a2a5fb36d4d4c069a438ad");add("supplier.tree",supplierRaw.tree.sha==="46cf2183ce728ec88424f2ea7dcddb68c65401ae");
  add("supplier.review.candidate",review.candidate.commit===supplierRaw.sha);add("supplier.review.source_only",review.status==="PASS_UNCOMPILED"&&review.native_acceptance===null&&review.control_approval===false);
  for(const[k,expected]of Object.entries({bytes:94061,sha256:"05d226b22823e1eac8e6a8314c0a5f16a1db02f9904d4d8836ca135b20d5c18a",git_blob_sha1:"ebd2d4ef3e3d4dd065c057eb83d1824130ae132f"}))add("case.source."+k,H.fingerprint(source)[k]===expected);
  for(const k of ["bytes","sha256","git_blob_sha1"]){add("supplier.source."+k,H.fingerprint(supplier)[k]===spec.current_source[k]);add("supplier.review.source."+k,H.fingerprint(supplier)[k]===review.source[k]);}
  const sourceRow=manifest.rows.find(x=>x.file==="draft/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.lean.txt"),auditRow=manifest.rows.find(x=>x.file==="draft/FullTypeAudit.lean.txt");
  for(const[k,b,r]of [["source",source,sourceRow],["audit",files["input/case/FullTypeAudit.lean.txt"],auditRow]])for(const f of ["bytes","sha256","git_blob_sha1"])add("case.manifest."+k+"."+f,H.fingerprint(b)[f]===r[f]);
  for(const key of ["original_binders","original_premises","conclusion_implications"])add("original.boundary."+key,publicTypes[key]===({original_binders:17,original_premises:14,conclusion_implications:5})[key]);
  add("literal.source.type.present",source.includes(publicTypes.complete_source_type));
  add("literal.audit.type.present",files["input/case/FullTypeAudit.lean.txt"].includes(publicTypes.complete_literal_audit_type));
  for(const row of headers.headers){add("header.literal:"+row.name,source.includes(row.header));for(const f of ["bytes","sha256","git_blob_sha1"])add("header.pin."+f+":"+row.name,H.fingerprint(row.header)[f]===row.identity[f]);}
  function declarations(s) {
    const re=/^(?:(?:private|protected|noncomputable) )*(?:theorem|lemma|def|abbrev|structure|instance|opaque) ([^\s(:]+)/gm;
    const ms=[...s.matchAll(re)];
    return ms.map((m,i)=>{const start=m.index;let end=i+1<ms.length?ms[i+1].index:s.length;const term=s.slice(start,end).search(/^end(?:\s|$)/m);if(term>=0)end=start+term;const text=s.slice(start,end),h=text.indexOf(":=");return{name:m[1],start,end,text,header:h>=0?text.slice(0,h):text,start_utf8:H.utf8(s.slice(0,start)).length,end_utf8:H.utf8(s.slice(0,end)).length};});
  }
  const current=declarations(source), prior=new Map(declarations(old).map(x=>[x.name,x])), sup=new Map(declarations(supplier).map(x=>[x.name,x]));
  const common=current.filter(x=>sup.has(x.name));
  const mapped=copy.copies.filter(x=>x.provider_file==="reference/EighteenthSource.lean.txt");
  add("shared.count",common.length===30);add("mapped.shared.count",mapped.length===30);
  add("shared.names.exact",H.canon(common.map(x=>x.name).sort())===H.canon(mapped.map(x=>x.name).sort()));
  let exact=0,changed=[];
  for(const c of common){
    const s=sup.get(c.name),p=prior.get(c.name),row=mapped.find(x=>x.name===c.name),same=c.text===s.text;if(same)exact++;else changed.push(c.name);
    add("shared.header:"+c.name,c.header===s.header);
    add("shared.old.copy:"+c.name,c.text===p.text);
    add("shared.old.kind:"+c.name,row.kind==="EXACT_PRIVATE_COPY");
    add("shared.old.range:"+c.name,row.current_start_utf8===c.start_utf8&&row.current_end_utf8===c.end_utf8);
    for(const f of ["bytes","sha256","git_blob_sha1"])add("shared.old.pin."+f+":"+c.name,H.fingerprint(c.text)[f]===row.current_copy_identity[f]);
  }
  add("shared.exact.count",exact===26);
  add("shared.changed.names",H.canon(changed.sort())===H.canon(["future_prefix_zero","future_zero_pair","future_sixteenth_nine","incoming_nine_bound"].sort()));
  const insertion="  have hMod17 : (8 + carry P (W - 17)) % 10 = 8 + carry P (W - 17) :=\n    Nat.mod_eq_of_lt (by omega)\n  rw [hMod17] at emit17\n";
  add("modulo.exact.spec",spec.insertion===insertion);add("modulo.bytes",H.fingerprint(insertion).bytes===126);
  add("modulo.sha256",H.fingerprint(insertion).sha256==="eb9fe855496376abb76208e1ee62a793e0c57f84b189f3d040c925c52957b174");
  const c=common.find(x=>x.name==="incoming_nine_bound"),s=sup.get(c.name),anchor=spec.anchor;
  add("modulo.current.absent",!c.text.includes(insertion));add("modulo.supplier.present",s.text.includes(insertion));
  const at=source.indexOf(anchor,c.start);add("modulo.insertion.byte",H.utf8(source.slice(0,at)).length===36929);add("modulo.insertion.line",source.slice(0,at).split("\n").length===802);
  const proof="  have hP17 : P 17 = 1 ∨ P 17 = 10 := by\n    rw [hU17] at emit17\n    have hd : P 17 / 10 = 0 ∨ P 17 / 10 = 1 := by omega\n    rcases hd with hd | hd <;> omega\n";
  add("affected.proof.same",c.text.includes(proof)&&s.text.includes(proof));
  const log=files["input/supplier/OriginalCompile.log"];add("actual.failure.seventeenth.only",log.includes("NineSeventeenthSupport.lean:1134:31")&&!log.includes("CaseExclusionSupport.lean:")&&!log.includes("NineEighteenthSupport.lean:"));
  add("actual.failure.not.eighteenth",spec.observed_failure_applies_directly_to_this_module===false);
  add("actual.failure.scope",spec.actual_failed_run===52044631773&&spec.actual_failed_job===160921217986);
  add("actual.failure.saved.rejected.axiom",log.includes("sorryAx"));

  const comparison=parse("COMPLETE_SHARED_DECLARATION_COMPARISON.json");
  add("comparison.rows",comparison.rows.length===common.length);
  let groupCount=0;
  for(const row of comparison.rows){
    const c=common.find(x=>x.name===row.name),s=sup.get(row.name);if(!c||!s){add("comparison.present:"+row.name,false);continue;}
    for(const[side,body]of [["current",c],["supplier",s]])for(const f of ["bytes","sha256","git_blob_sha1"])add("comparison.pin."+side+"."+f+":"+row.name,H.fingerprint(body.text)[f]===row[side][f]);
    add("comparison.exact:"+row.name,row.exact===(c.text===s.text));add("comparison.header:"+row.name,row.header_equal===(c.header===s.header));
    function reconstruct(text,groups,side,firstLine){
      const lines=text.split("\n"),out=[];let cursor=0;
      for(const g of groups){
        const old=side==="current"?g.before:g.after,replacement=side==="current"?g.after:g.before;
        const pos=g[side==="current"?"current_line":"supplier_line"]-firstLine;
        const oldLines=old?old.split("\n"):[];
        if(lines.slice(pos,pos+oldLines.length).join("\n")!==old)throw Error("diff mismatch "+row.name);
        out.push(...lines.slice(cursor,pos));if(replacement)out.push(...replacement.split("\n"));cursor=pos+oldLines.length;
      }
      out.push(...lines.slice(cursor));return out.join("\n");
    }
    add("comparison.forward:"+row.name,reconstruct(c.text,row.groups,"current",row.current.first_line)===s.text);
    add("comparison.inverse:"+row.name,reconstruct(s.text,row.groups,"supplier",row.supplier.first_line)===c.text);
    groupCount+=row.groups.length;
  }
  add("comparison.total.groups",groupCount===25);

  const failed=checks.filter(x=>!x.pass);
  return{schema:1,status:failed.length?"FAIL_STATIC_COPY_DATA_CHECKS":"PASS_STATIC_COPY_FINDING_DATA_ONLY",check_count:checks.length,failed_count:failed.length,failed,checks,summary:{shared_private_declarations:30,byte_identical_to_corrected_supplier:26,changed_private_declarations:changed,missing_modulo_bytes:126,all_shared_headers_unchanged:true,native_case_failure_inferred:false,source_edits:0,native_acceptance:false,full_case_source_approval:false}};
}
