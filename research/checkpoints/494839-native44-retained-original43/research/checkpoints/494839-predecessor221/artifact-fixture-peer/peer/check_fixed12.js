function auditHead13Fixed12(p, H) {
  const checks = [];
  function check(id, ok, detail) {
    checks.push({id, passed: !!ok, detail});
    if (!ok) throw new Error("FIXTURE_PEER_CHECK_FAILED:" + id);
  }
  function eq(a,b) { return JSON.stringify(a) === JSON.stringify(b); }
  function samePin(a,b) { return !!a && !!b && a.git_blob===b.git_blob && a.bytes===b.bytes && a.sha256===b.sha256; }
  function pinned(id, text, pin) { check(id, samePin(H.pin(text),pin), pin); }
  for (const name of ["fixture","baseline","reader","api","inverse","contract","reader_api","reader_peer","author_index","author_handoff"])
    pinned("whole:"+name,p[name].text,p[name].pin);
  const a=p.api.value, inv=p.inverse.value, c=p.contract.value;
  check("api_fixture_pin",samePin(a.fixture,p.fixture.pin),a.fixture);
  check("api_baseline_pin",samePin(a.baseline,p.baseline.pin),a.baseline);
  check("api_reader_pin",samePin(a.reader,p.reader.pin),a.reader);
  check("api_contract_pin",samePin(a.contract,p.contract.pin),a.contract);
  check("api_reader_foundation",samePin(a.reader_peer,p.reader_peer.pin),a.reader_peer);
  check("reader_peer_exact",samePin(p.reader_peer.value.reader,p.reader.pin) &&
    samePin(p.reader_peer.value.contract,p.contract.pin) &&
    p.reader_peer.value.checks===129 && p.reader_peer.value.failed===0,p.reader_peer.value.status);
  function declarations(text) {
    const lines=text.match(/[^\n]*\n|[^\n]+$/g)||[];
    const offsets=[];let pos=0;
    for(const line of lines){offsets.push(pos);pos+=line.length;}
    const result=[],parents=[];
    for(let i=0;i<lines.length;i++){
      const m=/^([ \t]*)(def|class) ([A-Za-z_][A-Za-z0-9_]*)\b/.exec(lines[i]);
      if(!m)continue;
      const indent=m[1].length;
      while(parents.length && parents[parents.length-1].indent>=indent)parents.pop();
      let end=text.length;
      for(let j=i+1;j<lines.length;j++){
        if(!lines[j].trim())continue;
        const ind=/^[ \t]*/.exec(lines[j])[0].length;
        if(ind<=indent){end=offsets[j];break;}
      }
      const name=m[3],qualified=[...parents.map(x=>x.name),name].join(".");
      const decorators=[];
      for(let j=i-1;j>=0;j--){
        const t=lines[j].trim();
        if(!t.startsWith("@"))break;
        if(/^[ \t]*/.exec(lines[j])[0].length!==indent)break;
        decorators.unshift(t);
      }
      result.push({name,qualified,kind:m[2],indent,start:offsets[i],end,decorators});
      parents.push({name,indent});
    }
    return result;
  }
  const scopes=[["fixture",a.fixture_own,69,29],["baseline",a.baseline_own,67,29],["reader",a.called_reader,32,23]];
  for(const [name,records,total,top] of scopes){
    const text=p[name].text, observed=declarations(text);
    check("ascii_byte_offsets:"+name,H.utf8(text).length===text.length,text.length);
    check("complete_declaration_count:"+name,observed.length===total && records.length===total,total);
    check("complete_top_level_count:"+name,observed.filter(x=>x.indent===0).length===top,top);
    check("unique_declaration_paths:"+name,new Set(records.map(x=>x.qualified_name)).size===total,total);
    for(let i=0;i<records.length;i++){
      const r=records[i],x=observed[i],id=name+":"+r.qualified_name;
      check("lexical_identity:"+id,r.name===x.name && r.qualified_name===x.qualified && r.kind===x.kind &&
        r.indent===x.indent && r.offset_start===x.start && r.offset_end===x.end,
        {observed:x,start:r.offset_start,end:r.offset_end});
      check("whole_span:"+id,text.slice(r.offset_start,r.offset_end)===r.full_source,r.full_pin);
      check("type_separator_body:"+id,r.type+r.separator+r.body===r.full_source &&
        r.separator==="\n" && r.type.endsWith(":"),r.type);
      pinned("full_pin:"+id,r.full_source,r.full_pin);
      pinned("type_pin:"+id,r.type,r.type_pin);
      pinned("body_pin:"+id,r.body,r.body_pin);
      check("decorators:"+id,eq(r.decorators,x.decorators),r.decorators);
    }
  }
  const fx=p.fixture.text,base=p.baseline.text;
  check("api_header_exact",fx.slice(0,a.fixture_own[0].offset_start)===a.source_header,a.source_header.length);
  check("api_registration_exact",fx.includes(a.tests_registration),a.tests_registration);
  check("api_entrypoint_exact",fx.endsWith(a.source_entrypoint),a.source_entrypoint);
  const tests=a.fixture_own.filter(x=>x.indent===0 && /^test_\d\d_/.test(x.name));
  const oldTests=a.baseline_own.filter(x=>x.indent===0 && /^test_\d\d_/.test(x.name));
  const registered=[...a.tests_registration.matchAll(/^\s+(test_\d\d_\w+),$/gm)].map(x=>x[1]);
  check("twelve_registration_names",tests.length===12 && eq(registered,tests.map(x=>x.name)) &&
    new Set(registered).size===12,registered);
  check("twelve_ids_preserved",eq(tests.map(x=>x.name.slice(5,7)),oldTests.map(x=>x.name.slice(5,7))) &&
    eq(tests.map(x=>x.name.slice(5,7)),Array.from({length:12},(_,i)=>String(i+1).padStart(2,"0"))),12);
  check("whole_inverse_subjects",samePin(inv.baseline,p.baseline.pin)&&samePin(inv.current,p.fixture.pin),inv.scope);
  check("whole_inverse18",inv.operations.length===18,18);
  for(const op of inv.operations){
    const id="inverse:"+op.index+":"+op.name;
    check(id+":old_span",base.slice(op.before_offset,op.before_offset+op.before.length)===op.before,op.before_offset);
    check(id+":new_span",fx.slice(op.after_offset,op.after_offset+op.after.length)===op.after,op.after_offset);
    pinned(id+":old_pin",op.before,op.before_pin);
    pinned(id+":new_pin",op.after,op.after_pin);
  }
  for(const [label,offset,field] of [["old","before_offset","before"],["new","after_offset","after"]]){
    const sorted=[...inv.operations].sort((x,y)=>x[offset]-y[offset]);
    for(let i=1;i<sorted.length;i++)check("inverse_nonoverlap:"+label+":"+i,
      sorted[i-1][offset]+sorted[i-1][field].length<=sorted[i][offset],sorted[i].name);
  }
  let forward=base,reverse=fx;
  for(const op of [...inv.operations].sort((x,y)=>y.before_offset-x.before_offset))
    forward=forward.slice(0,op.before_offset)+op.after+forward.slice(op.before_offset+op.before.length);
  for(const op of [...inv.operations].sort((x,y)=>y.after_offset-x.after_offset))
    reverse=reverse.slice(0,op.after_offset)+op.before+reverse.slice(op.after_offset+op.after.length);
  check("whole_forward_exact",forward===fx,H.pin(forward));
  check("whole_reverse_exact",reverse===base,H.pin(reverse));
  function jsonConstant(name){
    const marker=name+" = ",start=fx.indexOf(marker);
    check("constant_present:"+name,start>=0,name);
    const rest=fx.slice(start+marker.length),end=rest.indexOf("\n}");
    check("constant_end:"+name,end>=0,name);
    return JSON.parse(rest.slice(0,end+2));
  }
  check("fixed_reader_constant",samePin(jsonConstant("READER_PIN"),p.reader.pin),p.reader.pin);
  check("fixed_contract_constant",samePin(jsonConstant("CONTRACT_PIN"),p.contract.pin),p.contract.pin);
  check("eight_exact_metadata_constants",eq(jsonConstant("HISTORY_PINS"),c.bindings) &&
    Object.keys(c.bindings).length===8,Object.keys(c.bindings));
  check("contract12_13_2",c.required_synthetic_tests===12 && c.selected_members.length===13 &&
    c.original_raw_member_headers_only.length===2,{tests:12,selected:13,headers:2});
  const top=new Map(a.fixture_own.filter(x=>x.indent===0).map(x=>[x.name,x]));
  const body=n=>{if(!top.has(n))throw Error("missing named block:"+n);return top.get(n).full_source;};
  const snippets={
    deny_external_io:['(socket, "create_connection")','(socket.socket, "connect")','(socket.socket, "connect_ex")',
      '(socket.socket, "sendto")','(urllib.request, "urlopen")','(urllib.request.OpenerDirector, "open")',
      '(subprocess, "run")','(subprocess, "Popen")','(os, "system")','(os, "popen")','(gzip, "decompress")',
      '"posix_spawn"','"posix_spawnp"','side_effect=forbidden'],
    forbidden:['FORBIDDEN_ATTEMPTS.append("DENIED_BEFORE_EXTERNAL_ACTION")','raise AssertionError'],
    main:['with deny_external_io():','before = len(FORBIDDEN_ATTEMPTS)',
      'require(len(FORBIDDEN_ATTEMPTS) == before','and not FORBIDDEN_ATTEMPTS',
      'except BaseException as error:','options.report.open("xb")','return 0 if success else 1',
      'parser.add_argument("--report", required=True'],
    load_context:['require(pins(raw) == READER_PIN','cfg["bindings"] == HISTORY_PINS',
      'len(api.EXPECTED_SELECTED) == 13','len(api.ORIGINAL_OBJECT_PATHS) == 2',
      'cfg["required_synthetic_tests"] == 12','pins(Path(__file__).read_bytes()) == cfg["tests"]'],
    test_01_strict_json_pins_and_fixed_eight_bindings:['api.validate_frozen(ctx.cfg, ctx.gate)',
      'len(actual) == 8','for number, name in enumerate(bundle.record_bytes)',
      'refresh_result_pin=','refresh_handoff_pin='],
    test_02_actual_activation_inverse_and_live_archive_identity:['mock.patch.object(api, "git_read", side_effect=fake_git)',
      'api.validate_activation(raw, cfg, root)','and len(calls) == 7','api.validate_live(bundle.run, bundle.artifact)'],
    test_03_api_endpoint_confinement_request_limits_and_bounds:['/actions/jobs/','/logs','/git/refs',
      'client.archive_requests == 1','len(calls) == count','"single original Head13 artifact"',
      'all(row["retry_count"] == 0'],
    test_04_actual_redirect_stream_and_token_removal:['api.validate_redirect(url)',
      '"authorization" not in second and "cookie" not in second','len(calls) == 2',
      'FAKE_LOCATION not in json.dumps(descriptor)'],
    test_05_stream_bounds_deadlines_partial_and_exclusive:['"exact bounded prefix retained without retry"',
      '"final deadline"','"deadline equality includes final EOF"','"interrupted prefix unchanged"',
      'FileExistsError','response.read_sizes == []'],
    test_06_bounded_hash_archive_identity_and_utf8_parts:['"final deadline"','"hash wall"',
      'alias.symlink_to(path)','api.verify_archive(bundle.raw_archive)','b"".join(p["data"] for p in parts) == raw'],
    test_07_thirteen_selected_members_two_raw_headers_and_zip_limits:['entry.filename in api.EXPECTED_SELECTED',
      'len(opened) == 13','extra.filename not in opened','"both original raw copies"',
      '"raw member length"','"archive inspection final"'],
    test_08_original_metadata_envelope_and_compressed_identity:['checks == expected and compressed == bundle.compressed',
      '"raw_identity_verified": False','"object_reusable": False',
      '"complete original envelope fields"','data="AB=="','"exact compressed payload"'],
    test_09_blob_readback_cache_and_unknown_no_retry:['["POST", "GET"]','len(calls) == 2',
      '"post_unknown"','"read_unknown"','"never retried"','requests == before',
      'expected["git_blob"] not in failed.completed_blobs'],
    test_10_whole_archive_envelope_and_compressed_data_retention:['api.compress_archive(bundle.raw_archive',
      'api.retain_binary_parts(FakeAPI(), archive_gzip','b"".join(data for _, data in binary_calls) == archive_gzip',
      'len(ordinary) == 12','len(manifest["selected_members"]) == 13',
      '"raw_object_identity_verified", "object_reusable", "canonical_acceptance", "ledger_adoption"'],
    run_mocked_main:['"archive_published",) in events','"interpret_members",','"archive_compression_failure"',
      'latch_path.is_file()','state["archive_acquisition_started"] is True',
      'path.open("xb")','os.fsync(handle.fileno())',
      'mock.patch.object(api, "CustodyAPI", FakeAPI)','code = api.main()',
      'decoded == retained','FAKE_TOKEN not in retained.decode()'],
    test_11_main_success_latch_order_and_complete_retention:['run.code == 0',
      '"COMPLETE_ORIGINAL_ARTIFACT_AND_DATA_GZIP_RETAINED_RAW_PENDING"',
      'run.events.index(("archive_published",)) < run.events.index(("interpret_members",))',
      'len(run.hash_calls) == 2','run.result["deadline_policy"]["cooperative_seconds"] == 1080',
      'run.result["deadline_policy"]["hard_outer_minutes_including_stdout"] == 20'],
    test_12_main_failures_preserve_bytes_and_revoke_success:['run.code == 2',
      '"STOPPED_WITH_PRESERVED_ARCHIVE_AND_PUBLICATION_JOURNAL"',
      'run.events.count(("download",)) <= 1','"CREATE_DISPATCHED"',
      '("interpret_members",) not in run.events','complete_receipt_success_revoked',
      'archive_and_publication_journal_preserved','"existing execution is untouched"']
  };
  for(const [name,parts]of Object.entries(snippets))
    for(let i=0;i<parts.length;i++)check("coverage:"+name+":"+i,body(name).includes(parts[i]),parts[i]);
  const m=body("test_12_main_failures_preserve_bytes_and_revoke_success");
  const modes=/modes = \(([\s\S]*?)\)\n/.exec(m)[1];
  const names=[...modes.matchAll(/"([^"]+)"/g)].map(x=>x[1]);
  check("13_main_failure_modes",names.length===13 && new Set(names).size===13,names);
  const harness=body("run_mocked_main");
  for(const mode of names)check("failure_mode_has_injection:"+mode,harness.includes('"'+mode+'"'),mode);
  const calledNames=new Set(a.called_reader.map(x=>x.name));
  const sourceCalls=[...new Set([...fx.matchAll(/\bapi\.([A-Za-z_]\w*)\s*\(/g)].map(x=>x[1]))].sort();
  for(const name of sourceCalls)check("actual_reader_call_in_complete_api:"+name,calledNames.has(name),name);
  const readerTop=a.called_reader.filter(x=>x.indent===0);
  const readerBase=p.reader_api.value.current.blocks;
  check("reader_api_top_complete",readerTop.length===readerBase.length,readerTop.length);
  for(const block of readerBase){
    const record=readerTop.find(x=>x.name===block.name);
    check("reader_api_whole:"+block.name,record && record.full_source===block.full_source,block.pin);
  }
  return {schema:"p196-head13-artifact-fixed12-independent-static-comparison-v1",
    status:"PASS_SOURCE_API_INVERSE_MOCK_COVERAGE_ONLY",
    subjects:{fixture:p.fixture.pin,baseline:p.baseline.pin,reader:p.reader.pin,contract:p.contract.pin,api:p.api.pin,inverse:p.inverse.pin},
    counts:{checks:checks.length,failed:0,fixture_top_level:29,fixture_declarations:69,
      baseline_top_level:29,baseline_declarations:67,reader_top_level:23,reader_declarations:32,
      inverse_regions:18,required_cases:12,main_failure_modes:13,metadata_bindings:8,
      selected_members:13,unopened_raw_headers:2},
    checks,execution:{Python_AST:0,Python_import:0,fixture:0,reader:0,original_endpoint:0,
      artifact:0,raw_object_decode:0,native:0,query:0}};
}
