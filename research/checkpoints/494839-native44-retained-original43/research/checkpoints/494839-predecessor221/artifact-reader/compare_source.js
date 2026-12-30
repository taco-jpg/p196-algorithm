function inspectHead13CustodySource(baseline, current, inverse, constants, contract, originalWorkflow, H) {
  const checks=[];
  const check=(label,pass,detail=null)=>checks.push({label,pass:pass===true,detail});
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const count=(s,x)=>s.split(x).length-1;
  const extract=s=>{
    const marks=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[^\n]*/gm)];
    const ending=s.lastIndexOf('if __name__ == "__main__":');
    return {header:s.slice(0,marks[0].index),entrypoint:s.slice(ending),blocks:marks.map((m,i)=>{
      const full=s.slice(m.index,marks[i+1]?.index??ending);
      const methods=[...full.matchAll(/^    def ([A-Za-z_]\w*)[^\n]*/gm)];
      return {name:m[1],kind:m[0].startsWith("class ")?"class":"function",offset:m.index,
        full_source:full,pin:H.pin(full),methods:methods.map((z,j)=>{
          const text=full.slice(z.index,methods[j+1]?.index??full.length);
          return {name:z[1],full_source:text,pin:H.pin(text)};
        })};
    })};
  };
  const before=extract(baseline),after=extract(current);
  check("baseline complete pin",equal(H.pin(baseline),inverse.baseline));
  check("current complete pin",equal(H.pin(current),inverse.current));
  check("contract current reader",equal(contract.reader,H.pin(current)));
  check("eight whole edit regions",inverse.operations.length===8);
  let forward=baseline;
  for(const op of inverse.operations){check("forward unique "+op.name,count(forward,op.before)===1);forward=forward.replace(op.before,op.after);}
  check("whole forward exact",forward===current);
  let reverse=current;
  for(const op of [...inverse.operations].reverse()){check("reverse unique "+op.name,count(reverse,op.after)===1);reverse=reverse.replace(op.after,op.before);}
  check("whole reverse exact",reverse===baseline);
  check("complete original entrypoint",before.entrypoint===after.entrypoint);
  check("whole current decomposition",after.header+after.blocks.map(x=>x.full_source).join("")+after.entrypoint===current);
  check("whole baseline decomposition",before.header+before.blocks.map(x=>x.full_source).join("")+before.entrypoint===baseline);
  check("23 complete current top-level blocks",after.blocks.length===23);
  check("21 complete predecessor top-level blocks",before.blocks.length===21);
  const old=Object.fromEntries(before.blocks.map(x=>[x.name,x])),now=Object.fromEntries(after.blocks.map(x=>[x.name,x]));
  for(const row of inverse.unchanged_full_blocks){
    check("unchanged complete block "+row.name,old[row.name]?.full_source===now[row.name]?.full_source&&equal(now[row.name]?.pin,row.pin));
  }
  check("14 inherited whole blocks",inverse.unchanged_full_blocks.length===14);
  check("seven complete CustodyAPI methods",now.CustodyAPI.methods.length===7);
  for(const row of now.CustodyAPI.methods)check("method fully present "+row.name,current.includes(row.full_source)&&row.full_source.startsWith("    def "+row.name+"("));
  for(const [key,field] of [["TARGET","target"],["LIMITS","limits"],["BINDINGS","bindings"],["EXPECTED_SELECTED","selected_members"],["ORIGINAL_OBJECT_PATHS","original_raw_member_headers_only"],["ALLOWED_ROOTS","allowed_archive_roots"]])check("exact contract "+key,equal(constants[key],contract[field]));
  check("eight immutable original metadata files",Object.keys(constants.BINDINGS).length===8);
  check("thirteen selected members",constants.EXPECTED_SELECTED.length===13&&new Set(constants.EXPECTED_SELECTED).size===13);
  check("two raw object headers only",constants.ORIGINAL_OBJECT_PATHS.length===2&&constants.ORIGINAL_OBJECT_PATHS.every(x=>!constants.EXPECTED_SELECTED.includes(x)));
  check("first artifact transfer only",constants.TARGET.prior_artifact_acquisitions===0&&constants.TARGET.current_transfer_ordinal===1&&constants.TARGET.maximum_current_archive_acquisitions===1);
  check("fixed12 mandatory contract",contract.required_synthetic_tests===12&&contract.execution_policy.hosted_AST_required&&contract.execution_policy.hosted_fixed12_required);
  check("inert contract",contract.ready===false&&contract.status==="INERT_SOURCE_ONLY_FIXED12_AND_FINAL_BINDINGS_PENDING");
  for(const key of ["original_job_log_requests","Lean_invocations","source_invocations","raw_object_gzip_decodes","object_installations","Git_ref_changes"])check("zero action contract "+key,contract[key]===0);
  for(const key of ["canonical_acceptance","ledger_adoption"])check("false adoption contract "+key,contract[key]===false);
  const main=now.main.full_source,api=now.CustodyAPI.full_source,read=now.read_members.full_source,member=now.validate_member_metadata.full_source;
  const precedes=(a,b)=>main.indexOf(a)>=0&&main.indexOf(b)>main.indexOf(a);
  check("exclusive fsynced latch before sole archive call",precedes('.open("xb")','api.download_archive(archive_path)')&&precedes('os.fsync(handle.fileno())','api.download_archive(archive_path)')&&count(main,'api.download_archive(archive_path)')===1);
  check("archive retention before selected reads",precedes('retain_binary_parts(api, archive_gzip','read_members(archive_bytes, inspection_deadline)'));
  check("archive manifest remote before selected reads",precedes('api.put_blob(archive_record_raw','read_members(archive_bytes, inspection_deadline)'));
  check("single artifact endpoint without original log route",api.includes('"/actions/artifacts/"')&&!api.includes('"/logs"')&&!api.includes('"/jobs/"'));
  check("unknown blob create never retried",api.includes('sha not in self.expected_blobs')&&api.indexOf('self.expected_blobs.add(sha)')<api.indexOf('self.json_request("POST"'));
  check("blob complete binary readback",api.includes('decoded == data')&&api.includes('verify_bytes(decoded, expected)')&&api.includes('observed["size"] == len(data)'));
  check("no reference mutations",!api.includes('"/git/refs"')&&!api.includes('"/git/trees"')&&!api.includes('"/git/commits"'));
  check("no raw object expansion",!current.includes("gzip.decompress(")&&!current.includes("zlib.decompress(")&&!current.includes(".extractall(")&&!current.includes(".extract("));
  check("selected-only ZIP payload reads",read.includes('if name in EXPECTED_SELECTED:')&&count(read,'archive.open(entry, "r")')===1&&read.indexOf('if name in EXPECTED_SELECTED:')<read.indexOf('archive.open(entry, "r")'));
  check("unselected raw headers never read",read.includes('seen_objects == set(ORIGINAL_OBJECT_PATHS)')&&read.includes('"payload_read": False'));
  check("exact original result bytes",member.includes('verify_bytes(members[EVIDENCE_PREFIX + "/RESULT.json"], BINDINGS["ORIGINAL_RESULT.json"])'));
  check("exact original subject/process joins",member.includes('== row and')&&member.includes('== row["execution"]'));
  check("original canonical gzip carrier validation",member.includes('base64.b64decode(envelope["data"], validate=True)')&&member.includes('hashlib.sha256(compressed).hexdigest() == envelope["compressed_sha256"]'));
  check("original AST37 and failures retained",member.includes('fixtures["required_tests"] == 37')&&member.includes('outer["returncode"] == 1')&&member.includes('outer["wall_limit_minutes"] == 185'));
  check("controller deadline starts at main entry",main.startsWith('def main():\n    controller_deadline = time.monotonic() + LIMITS["controller_wall_seconds"]'));
  check("both bounded archive hash passes",count(main,'time.monotonic() + LIMITS["hash_wall_seconds"]')===3&&main.includes('final_hash_deadline')&&main.includes('archive_hash_deadline'));
  check("post-finalization deadline and success revocation",main.includes('"post-finalization controller deadline"')&&main.includes('"complete_receipt_success_revoked": True')&&main.includes('"hard_outer_minutes_including_stdout"'));
  check("whole archive upload original uncompressed ZIP",originalWorkflow.includes('compression-level: 0')&&originalWorkflow.includes('head25-thirteen-cover-two-source-work/new-lib/'));
  check("hard20min2GiB contract",constants.LIMITS.outer_wall_minutes===20&&constants.LIMITS.address_space_bytes===2147483648&&constants.LIMITS.controller_wall_seconds===1080);
  check("literal result marker matches contract",main.includes('print("'+contract.result_marker+'" + encoded'));
  check("literal successful status matches contract",main.includes('result["status"] = "'+contract.success_status+'"'));
  return {
    comparison:{schema:"p196.head13.artifact_reader.author_static_comparison.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL_SOURCE_ONLY",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,subject_invocations:0,Python_AST_invocations:0,fixture_invocations:0,artifact_requests:0,raw_object_gzip_decodes:0},
    api:{schema:"p196.head13.artifact_reader.complete_api.v1",source:H.pin(current),baseline:H.pin(baseline),contract:H.pin(JSON.stringify(contract,null,2)+"\n"),complete_source:current,complete_baseline_source:baseline,current:after,baseline_api:before,constants,methodology:"Lexical source slicing and full-byte comparison only. No Python import, AST, fixture, reader, payload or native invocation.",current_top_level_blocks:after.blocks.length,baseline_top_level_blocks:before.blocks.length}
  };
}
