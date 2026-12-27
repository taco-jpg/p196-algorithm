"use strict";
function verifyK1FoundationPairIndependent(input, U) {
  const checks = [];
  const need = (x, m) => { if (!x) throw new Error(m); };
  const check = (label, ok) => { need(ok, label); checks.push({label, status:"PASS"}); };
  const canonical = x => x === null || typeof x !== "object" ? JSON.stringify(x)
    : Array.isArray(x) ? "[" + x.map(canonical).join(",") + "]"
    : "{" + Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",") + "}";
  const equal = (a,b) => canonical(a) === canonical(b);
  const pin = r => ({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob || r.computed_git_blob});
  const identity = raw => pin(U.rawIdentity(U.utf8Encode(raw,U.LIMITS.logical_record_bytes)));
  const matches = (raw,rec) => equal(identity(raw),pin(rec));
  const verified = (entry,label) => {
    need(entry && typeof entry.raw === "string" && matches(entry.raw,entry.record),label);
    return entry.raw;
  };
  const json = raw => JSON.parse(raw);
  const once = (text,part) => part.length > 0 && text.split(part).length === 2;
  const lines = (text,re) => [...text.matchAll(re)].map(m=>m[1]);
  const block = (text,start) => {
    const ls=text.split("\n"), at=ls.findIndex(l=>l.startsWith(start));
    need(at>=0,"missing Python source block "+start);
    const indent=ls[at].match(/^ */)[0].length;
    let end=at+1;
    for (;end<ls.length;end++) {
      if (ls[end].trim() && ls[end].match(/^ */)[0].length <= indent) break;
    }
    return ls.slice(at,end).join("\n").trimEnd()+"\n";
  };
  const sameBlock = (a,b,start) => block(a,start) === block(b,start);
  const topDiff = (a,b) => [...new Set([...Object.keys(a),...Object.keys(b)])]
    .filter(k=>!equal(a[k],b[k])).sort();
  check("Independent input is source-only and current runtime is unbound",
    input.schema === "p196-k1-foundation-pair-independent-input-v1"
    && input.current_execution === null && input.actions.provider === 0
    && input.actions.native === 0 && input.actions.python === 0 && input.actions.refs === 0);
  check("Inherited baseline authorship is disclosed",
    input.authorship.reviewer === "/root/zero_gap_review"
    && input.authorship.inherited_generic_baseline_authored_by_reviewer === true
    && input.authorship.current_K1_component_authored_by_reviewer === false
    && input.authorship.original_mathematics_reproved === false);
  const a=json(verified(input.author_input,"complete original author input"));
  check("Original author input has its fixed identity",
    pin(input.author_input.record).git_blob==="08bb2577350350902087c6e7b7603b4392958336");
  check("Byte utility is the retained lossless utility",
    verified(a.utility,"byte utility").length>0
    && pin(a.utility.record).git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  const idx=json(verified(input.author_index,"author index"));
  const contract=json(verified(input.contract,"contract"));
  const authorReview=json(verified(input.author_review,"author review"));
  const authorChecks=json(verified(input.author_checks,"author checks"));
  verified(input.author_verifier,"author verifier");
  check("All final author metadata identities are fixed",
    pin(input.author_index.record).git_blob==="f69953e7f186eef2fc28cb6b211e19e6927b6b09"
    && pin(input.author_verifier.record).git_blob==="e62a732458c10f4feb98f0b8739303d73da96982"
    && pin(input.author_checks.record).git_blob==="c8c1bdd5219c9c8b0ab746d9553d7aaf560d2176"
    && pin(input.contract.record).git_blob==="fed7f61f6c79d27f0728245576aac6006fb726a3"
    && pin(input.author_review.record).git_blob==="2a968c7254e996c7f5929bdf7ccf7a6f91b07d92");
  check("Author198 exact-once reproduction is retained without rerunning it",
    input.author_reproduction.status==="EXACT_ONCE"
    && input.author_reproduction.checks===198 && authorChecks.count===198
    && authorChecks.status==="PASS_SOURCE_ONLY_INACTIVE"
    && equal(pin(input.author_reproduction.verifier_record),pin(input.author_verifier.record))
    && equal(pin(input.author_reproduction.input_record),pin(input.author_input.record))
    && equal(pin(input.author_reproduction.result_record),pin(input.author_checks.record))
    && input.author_reproduction.old_suites===0
    && input.author_reproduction.combined_audit117_reruns===0);
  check("No old proof, baseline, or combined-audit suite is repeated",
    equal(a.no_old_suite_reproduction,{baseline:0,source_proofs:0,combined_audit_117:0})
    && input.actions.old_proof_suites===0 && input.actions.combined_audit_117===0);
  const f=a.files;
  check("All21 complete selected files are present",Object.keys(f).length===21);
  for (const [path,entry] of Object.entries(f))
    check("Exact whole selected file: "+path,matches(entry.raw,entry.record));
  const inv=json(verified(a.inverse,"complete inverse"));
  check("Complete inverse identity and counts",
    pin(a.inverse.record).git_blob==="b9e73222cb57d18a2635053c2df6789c75b022e7"
    && equal(inv.counts,{pairs:21,derivations:3,literal_copies:14,creations:4,stages:36,positions:51})
    && inv.pairs.length===21 && new Set(inv.pairs.map(p=>p.path)).size===21);
  let stages=0,positions=0,literal=0,created=0,derived=0;
  for (const p of inv.pairs) {
    need(f[p.path] && p.after===f[p.path].raw && matches(p.before,p.before_record)
      && matches(p.after,p.after_record) && equal(pin(p.after_record),pin(f[p.path].record)),
      "inverse endpoints "+p.path);
    let current=p.before;
    const boundaries=[current];
    for(const st of p.stages) {
      need(matches(current,st.before_record),"stage before "+p.path+" / "+st.label);
      let next="",cursor=0,previousAfter=0;
      for(const q of st.positions) {
        need(Number.isInteger(q.before_offset_utf16) && Number.isInteger(q.after_offset_utf16)
          && q.before_offset_utf16>=cursor && q.after_offset_utf16>=previousAfter,
          "ordered offsets "+p.path+" / "+st.label);
        need(current.slice(q.before_offset_utf16,q.before_offset_utf16+q.before.length)===q.before,
          "forward literal "+p.path+" / "+st.label);
        need(U.utf8Encode(current.slice(0,q.before_offset_utf16),U.LIMITS.logical_record_bytes).length
          ===q.before_offset_bytes,"forward byte offset "+p.path+" / "+st.label);
        next+=current.slice(cursor,q.before_offset_utf16);
        need(next.length===q.after_offset_utf16,"after UTF16 offset "+p.path+" / "+st.label);
        need(U.utf8Encode(next,U.LIMITS.logical_record_bytes).length===q.after_offset_bytes,
          "after byte offset "+p.path+" / "+st.label);
        next+=q.after;
        cursor=q.before_offset_utf16+q.before.length;
        previousAfter=q.after_offset_utf16+q.after.length;
        positions++;
      }
      next+=current.slice(cursor);
      need(matches(next,st.after_record),"stage after "+p.path+" / "+st.label);
      let restored=next;
      for(const q of [...st.positions].reverse()) {
        need(restored.slice(q.after_offset_utf16,q.after_offset_utf16+q.after.length)===q.after,
          "inverse literal "+p.path+" / "+st.label);
        restored=restored.slice(0,q.after_offset_utf16)+q.before+
          restored.slice(q.after_offset_utf16+q.after.length);
      }
      need(restored===current,"stage inverse equality "+p.path+" / "+st.label);
      current=next; boundaries.push(next); stages++;
    }
    need(current===p.after,"whole forward "+p.path);
    for(let i=p.stages.length-1;i>=0;i--) {
      const st=p.stages[i];
      for(const q of [...st.positions].reverse())
        current=current.slice(0,q.after_offset_utf16)+q.before+current.slice(q.after_offset_utf16+q.after.length);
      need(current===boundaries[i],"whole reverse boundary "+p.path);
    }
    need(current===p.before,"whole inverse "+p.path);
    if(p.stages.length===0){literal++;need(p.before===p.after,"literal copy "+p.path);}
    else if(p.before===""){created++;need(p.origin==="WHOLE_FILE_CREATION","creation origin");}
    else derived++;
    check("Complete forward/reverse positioned inverse: "+p.path,true);
  }
  check("Exactly36 stages and51 positions;14 copies,4 creations,3 derivations",
    stages===36 && positions===51 && literal===14 && created===4 && derived===3);
  const old=verified(a.baseline.controller,"baseline controller");
  const oldS=json(verified(a.baseline.scope,"baseline scope"));
  const oldB=json(verified(a.baseline.binding,"baseline inactive binding"));
  const code=f["k1_foundation_pair.py"].raw,s=json(f["scope.json"].raw),b=json(f["run-binding.inactive.json"].raw);
  check("Only the three selected current bodies derive from the executed baseline",
    inv.pairs[0].before===old && inv.pairs[1].before===a.baseline.scope.raw
    && inv.pairs[2].before===a.baseline.binding.raw
    && pin(a.baseline.controller.record).git_blob==="b4e2995be267cdf4e78021758f8340a33b4337f2");
  check("Scope changes are the exact nine documented top-level fields",
    equal(topDiff(oldS,s),["counts","dependency_closure","fixed_input_files","paths","qualification","schema","source_control","status","targets"]));
  check("Binding changes are only mode/schema/state/controller/scope",
    equal(topDiff(oldB,b),["controller_record","schema","scope_record","state","supplier_mode"]));
  check("Selected controller, scope and inactive binding pins",
    pin(f["k1_foundation_pair.py"].record).git_blob==="12952f07e3a5a2541d7d2dfe8bbd9d6462f132e0"
    && pin(f["scope.json"].record).git_blob==="930966e67d3444a5660594e38f250dda55babda5"
    && pin(f["run-binding.inactive.json"].record).git_blob==="b1de7acf3656769b60cdbe06328c5c428cd47fb2"
    && equal(pin(b.controller_record),pin(f["k1_foundation_pair.py"].record))
    && equal(pin(b.scope_record),pin(f["scope.json"].record)));
  const specLiteral=JSON.parse(code.match(/^SPEC = (\{[^\n]+\})$/m)[1]);
  check("Controller pins complete scope bytes",equal(pin(specLiteral),pin(f["scope.json"].record)));
  for(const name of ["require","local_module","pin","valid_pin","sha_record","exact_paths"])
    check("Literal baseline function "+name,sameBlock(code,old,"def "+name+"("));
  check("Entire CompactInput class is unchanged",sameBlock(code,old,"class CompactInput:"));
  const owned=code.slice(code.indexOf("class KOneFoundationPair("));
  const oldOwned=old.slice(old.indexOf("class FreshTwo("));
  for(const name of ["__init__","export","validate_parent_receipt","observed_compiler"])
    check("Literal inherited component method "+name,sameBlock(owned,oldOwned,"    def "+name+"("));
  check("Previously reviewed checked_pin alias remains defined before use",
    code.includes("checked_pin = valid_pin") && code.indexOf("checked_pin = valid_pin")<code.indexOf("def validate_parent_receipt"));
  const helperPins={
    "helpers/standalone_gate.py":"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a",
    "helpers/export_stage_bytes.py":"690777b2d99c3ea6284581dbe5f4f1c423d58e91",
    "helpers/exact_r95.py":"9508f5a49a780be7e3a6f3bc698c6cf46ebae62c"
  };
  for(const [path,git] of Object.entries(helperPins))
    check("Frozen native helper retained: "+path,pin(f[path].record).git_blob===git
      && inv.pairs.find(p=>p.path===path).before===f[path].raw);
  check("Runtime, limits, exact parent, ledger and helper metadata remain literal",
    ["runtime","limits","allowed_axioms","exporter_limits","admitted_parent","parent_contract","parent_context",
      "compact_producer","preparation_limits","helpers"].every(k=>equal(s[k],oldS[k])));
  check("Strict exact R95 manifest and4672 files",
    s.runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
    && s.runtime.regular_file_count===4672 && s.runtime.current_runtime_provider_requests===0);
  check("Finite1800 wall/CPU,60 audit,30 compiler,3 cleanup,8GiB and one thread",
    s.limits.overall_wall_seconds===1800 && s.limits.overall_cpu_seconds===1800
    && s.limits.per_audit_wall_seconds===60 && s.limits.compiler_version_wall_seconds===30
    && s.limits.cleanup_wall_seconds===3 && s.limits.virtual_memory_bytes===8589934592
    && s.limits.one_cpu===true && s.limits.threads===1 && s.limits.default_stack_unchanged===true);
  const engine=f["helpers/standalone_gate.py"].raw;
  check("Strict warnings-as-errors compile flags remain active",
    engine.includes('FLAGS = ["-j1", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true"]'));
  const nativeStage=block(engine,"    def stage("),process=block(engine,"    def process(");
  check("Compile/audit use strict Lean flags; replay uses the same named installed object",
    nativeStage.includes('command = [str(self.lean), *FLAGS, "--root=" + str(self.context)')
    && nativeStage.includes('command = [str(self.checker), "-v", module]')
    && nativeStage.includes('require(module not in self.objects, "Refusing to compile an existing object")'));
  check("Every native stage preserves preceding context; replay/audit preserve exact object",
    nativeStage.includes('all(after[p] == before[p] for p in before)')
    && nativeStage.includes('require(after == before, "Imported audit changed objects or source bytes")')
    && nativeStage.includes('require(after == before, "Official replay changed its object or imports")'));
  const counts={fresh_modules:2,new_full_endpoints:5,explicit_arguments:47,source_compiles:2,
    same_object_replays:2,full_audit_files:2,native_stages:6,retained_parent_objects:25,
    retained_parent_context_files:60,new_fixed_source_audit_files:4,initial_context_files:64,
    final_context_objects:27,final_context_files:66,accepted_dependency_compiles:0,
    accepted_dependency_replays:0,infrastructure_compiles:0,canonical_ledger_entries_added:0,
    primary_explicit_arguments:30,supplemental_explicit_arguments:17,full_audit_examples:7};
  const api=json(f["API.json"].raw),types=json(f["FullTypes.json"].raw),closure=json(f["ReadClosure.json"].raw);
  check("Counts agree across scope/API/contract/index/author checks",
    [s.counts,api.counts,contract.counts,idx.scope,authorChecks.counts].every(v=>equal(v,counts)));
  check("Two sources have only the exact accepted Foundation dependency",
    s.targets.length===2 && s.infrastructure.length===0 && s.dependency_closure.length===1
    && s.targets.every(r=>equal(r.imports,["P196.Foundations.LychrelDigitSums"])));
  check("Accepted Foundation source and object match the R95 parent",
    verified(a.foundation,"Foundation source").length>0
    && pin(a.foundation.record).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"
    && pin(s.dependency_closure[0].source).git_blob===pin(a.foundation.record).git_blob
    && s.dependency_closure[0].object.bytes===13922984
    && s.dependency_closure[0].object.sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4");
  const expectedSource=["4f4d0bc5d556d64d863f18c0e9d85f802732a091","90d7d214965a7589206e6b327523720998448f89"];
  const expectedAudit=["b11b01303e759b1d9b6ab4a29614ca8f40675528","110056805d687d0b1bd361d773ba7b0d09f54cfd"];
  const expectedPrimary=[[6,4],[4,5,11]],expectedSupplemental=[[6],[11]];
  let endpoints=0,primaryArgs=0,suppArgs=0,examples=0;
  for(let i=0;i<2;i++){
    const r=s.targets[i],source=f[r.source.path].raw,audit=f[r.audit.path].raw;
    const namespace=r.module.replace(/^P196\./,"");
    check("Literal source/audit owner selection "+r.module,
      pin(r.source).git_blob===expectedSource[i] && pin(r.audit).git_blob===expectedAudit[i]
      && matches(source,r.source)&&matches(audit,r.audit)
      && equal(pin(r),pin(r.source)));
    check("Foundation-only import and correct module audit import "+r.module,
      equal(lines(source,/^import (\S+)$/gm),r.imports)
      && equal(lines(audit,/^import (\S+)$/gm),[r.module]));
    check("Actual theorem namespace omits P196 "+r.module,
      equal(lines(source,/^namespace (\S+)$/gm),[namespace])
      && source.includes("\nend "+namespace+"\n")
      && r.endpoints.every(ep=>ep.startsWith(namespace+".")));
    check("Complete nonempty source query set resolves to all qualified endpoints "+r.module,
      equal(lines(source,/^#print axioms (\S+)$/gm),r.source_print_names)
      && equal(r.source_print_names.map(n=>namespace+"."+n),r.endpoints)
      && equal(r.source_axiom_endpoints,r.endpoints)
      && r.source_axiom_query_status==="ALL_PUBLIC_ENDPOINTS_QUERIED");
    check("Imported audit has only unique primary endpoint queries "+r.module,
      equal(lines(audit,/^#print axioms (\S+)$/gm),r.endpoints)
      && equal(r.audit_axiom_endpoints,r.endpoints)
      && new Set(r.audit_axiom_endpoints).size===r.full_statements.length);
    check("Full primary and supplemental arities "+r.module,
      equal(r.full_statements.map(h=>h.explicit_arguments),expectedPrimary[i])
      && equal(r.supplemental_statements.map(h=>h.explicit_arguments),expectedSupplemental[i])
      && equal(r.audit_example_arities,[...expectedPrimary[i],...expectedSupplemental[i]]));
    for(const st of r.full_statements){
      check("Literal whole source and audit header/caller "+st.endpoint,
        once(source,st.public_header+" := by") && once(audit,st.full_header+st.header_delimiter)
        && once(audit,st.full_call) && st.argument_names.length===st.explicit_arguments
        && st.audit_git_blob===expectedAudit[i]);
      endpoints++;primaryArgs+=st.explicit_arguments;
    }
    for(const st of r.supplemental_statements){
      check("Literal complete supplemental example "+st.endpoint,
        once(audit,st.full_block) && once(audit,st.full_header+st.header_delimiter)
        && st.full_block.includes(st.full_call) && r.endpoints.includes(st.endpoint)
        && st.argument_names.length===st.explicit_arguments && st.audit_git_blob===expectedAudit[i]);
      suppArgs+=st.explicit_arguments;
    }
    const n=(audit.match(/^example(?:\s|$)/gm)||[]).length;
    check("Separate audit example and unique endpoint counts "+r.module,
      n===r.audit_examples && n===[3,4][i]
      && r.primary_explicit_arguments===expectedPrimary[i].reduce((x,y)=>x+y,0)
      && r.supplemental_explicit_arguments===expectedSupplemental[i][0]
      && r.audit_explicit_arguments===r.primary_explicit_arguments+r.supplemental_explicit_arguments);
    examples+=n;
    check("FullTypes/API retain every exact statement and supplemental block "+r.module,
      equal(api.targets[i],r) && types.targets[i].module===r.module
      && equal(types.targets[i].public_statements,r.full_statements)
      && equal(types.targets[i].supplemental_examples,r.supplemental_statements));
    check("New paths are distinct and cannot overwrite accepted parent "+r.module,
      r.context_object===r.module.replace(/\./g,"/")+".olean"
      && r.context_source===r.module.replace(/\./g,"/")+".lean"
      && !s.parent_context[r.context_object]&&!s.parent_context[r.context_source]&&!s.parent_context[r.context_audit]
      && r.source_native_acceptance===null && r.prior_native_attempts===0);
  }
  check("Five primary endpoints plus two supplemental examples total47 arguments",
    endpoints===5 && primaryArgs===30 && suppArgs===17 && examples===7);
  check("All four fixed source/audit inputs match the selected targets",
    equal(s.fixed_input_files,s.targets.flatMap(r=>[{path:r.source.path,record:pin(r.source)},{path:r.audit.path,record:pin(r.audit)}])));
  check("Three-node/two-edge source closure and no target-target edge",
    closure.project_source_nodes===3 && closure.project_import_edges===2 && closure.inter_target_edges===0
    && closure.source_graph.length===3 && closure.source_graph.slice(1).every(r=>equal(r.imports,["P196.Foundations.LychrelDigitSums"])));
  check("Seven examples do not inflate inherited audit full_interface_count",
    nativeStage.includes('"full_interface_count": len(row["full_statements"]) if kind == "audit" else None')
    && api.ordered_stages.filter(r=>r.kind==="audit").map(r=>r.unique_primary_public_endpoints).join(",")==="2,3"
    && api.ordered_stages.filter(r=>r.kind==="audit").map(r=>r.examples).join(",")==="3,4");
  const specFn=block(code,"def load_spec("),prepare=block(owned,"    def prepare("),
    run=block(owned,"    def run("),close=block(owned,"    def close_receipt("),main=block(code,"def main(");
  check("Runtime scope explicitly gates every arity and complete nonempty query set",
    specFn.includes("== [[6, 4], [4, 5, 11]]") && specFn.includes("== [[6], [11]]")
    && specFn.includes("== [[6, 4, 6], [4, 5, 11, 11]]")
    && specFn.includes('r["source_axiom_endpoints"] == r["endpoints"] == r["audit_axiom_endpoints"]')
    && specFn.includes('len(r["source_print_names"]) == len(r["endpoints"]) > 0'));
  check("Runtime gates all exact primary and supplemental blocks before compiling",
    prepare.includes('source_text.count(statement["public_header"] + " := by") == 1')
    && prepare.includes('audit_text.count(statement["full_call"]) == 1')
    && prepare.includes('for statement in row["supplemental_statements"]:')
    && prepare.includes('audit_text.count(statement["full_block"]) == 1'));
  check("Runtime source/audit queries and whole example counts are explicit",
    prepare.includes('== row["source_print_names"]')
    && prepare.includes('== row["audit_axiom_endpoints"]')
    && prepare.includes('== row["audit_examples"]')
    && prepare.includes("no query is not an axiom-free observation"));
  check("Restore25 objects/35 fixed texts before adding four source/audit files",
    prepare.includes("len(self.objects) == 25 and len(self.context_fixed) == 35")
    && prepare.includes('len(self.parent_snapshot) == 60')
    && prepare.includes('len(self.context_snapshot()) == 64')
    && Object.keys(s.parent_context).length===60
    && Object.keys(s.parent_context).filter(p=>p.endsWith(".olean")).length===25);
  check("Exact six compile/replay/audit stages precede module acceptance",
    run.includes('for row in self.scope["targets"]:') && run.includes('for kind in ("compile", "replay", "audit"):')
    && run.indexOf('self.stage(number, kind, row, "NEW_SOURCE")')<run.indexOf('self.accepted[row["module"]] =')
    && equal(api.ordered_stages.map(x=>x.name),["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit"]));
  check("Compile/audit axiom equality remains mandatory before acceptance",
    run.includes('require(observations["compile"] == observations["audit"]')
    && run.indexOf('require(observations["compile"] == observations["audit"]')<run.indexOf('self.accepted[row["module"]] ='));
  check("Axiom parser rejects duplicate, missing, unexpected and disallowed observations",
    block(engine,"def observed_axioms(").includes("require(set(values) == set(expected)")
    && block(engine,"def observed_axioms(").includes("require(name not in values")
    && block(engine,"def observed_axioms(").includes("set(x) <= set(allowed)"));
  check("Acceptance records primary/supplemental/query evidence separately",
    ['"supplemental_statements": row["supplemental_statements"]',
     '"full_audit_example_count": row["audit_examples"]',
     '"source_axiom_query_count": len(row["source_axiom_endpoints"])',
     '"source_observed_axioms": observations["compile"]','"observed_axioms": observations["audit"]',
     '"fresh_full_endpoint_count": 5','"fresh_explicit_arguments": 47',
     '"fresh_primary_explicit_arguments": 30','"fresh_supplemental_explicit_arguments": 17',
     '"fresh_full_audit_examples": 7'].every(v=>run.includes(v)));
  check("Both literal compiler observers run before and after native",
    run.includes('self.observed_compiler("before-native")')
    && run.includes('self.observed_compiler("after-native")')
    && run.indexOf('self.observed_compiler("after-native")')>run.indexOf('self.accepted[row["module"]] ='));
  check("Successful context requires exactly27 objects/66 files and all six PASS stages",
    run.includes("len(self.accepted) == 2 and len(self.objects) == 27 and len(final) == 66")
    && run.includes('len(self.stage_records) == 6 and all(r["status"] == "PASS"')
    && run.includes("all(self.objects[m] == old for m, old in self.parent_objects.items())")
    && run.includes("all(final[p] == old for p, old in self.parent_snapshot.items())"));
  check("Final integrity/export checks and finite budget precede acceptance status",
    run.includes("self.protected_unchanged(full=True)")
    && run.includes("not self.export_errors and not self.raw_exporter.missing_members")
    && run.indexOf("self.remaining()")<run.indexOf('self.status = "K1_TWO_MODULES_FIVE_ENDPOINTS_SEVEN_EXAMPLES47_ACCEPTED"'));
  check("No canonical key, synthetic trace, ledger insertion or accepted-prefix rerun",
    ['"retained_prefix_recompilations": 0','"retained_prefix_replays": 0',
     '"retained_prefix_audit_reruns": 0','"canonical_replay_key": None',
     '"canonical_ledger_written": False','"canonical_ledger_entries_added": 0',
     '"trace_synthesized": False','"provider_requests_by_component": 0'].every(v=>run.includes(v)));
  check("Failure custody retains attempted records without treating partial objects as accepted",
    close.includes('"partial_object_presence_is_not_acceptance": True')
    && close.includes('"accepted_fresh_modules": self.accepted')
    && close.includes('"present_fresh_objects": partial')
    && close.includes("FAILED_NO_FULL_K1_FOUNDATION_PAIR_ACCEPTANCE")
    && main.includes("gate.close_receipt(failure)")
    && main.includes("FAILED_BEFORE_NATIVE"));
  check("Attempted stage raw export remains in finally",
    run.includes('finally:\n                    self.export("stage", name)')
    && close.includes('self.export("required", "attempt-result.json")')
    && close.includes("self.raw_exporter.collect_existing()"));
  const receipt=json(f["source-control/CombinedAuditPeerReceipt.json"].raw);
  check("Completed117 combined-audit receipt is reused without proof or suite execution",
    receipt.status==="FULL_LITERAL_READBACK_EXACT_REPRODUCTION_SOURCE_ONLY_UNCOMPILED"
    && receipt.checks===117 && receipt.defects===0 && receipt.total_examples===7
    && receipt.total_arguments===47 && s.source_control.combined_audit_suite_rerun===0
    && s.source_control.combined_audit_complete_review.git_blob==="e1a5b801690a9e1f54a9e6ebc6b6b4204ce2eccc");
  for(const [name,entry] of Object.entries(a.authority))
    check("Existing source authority retained without rerun: "+name,matches(entry.raw,entry.record));
  check("No native attempt or hidden extra supplier scope",
    equal(api.prior_native_attempts,[0,0]) && s.infrastructure.length===0
    && s.provider_requests_by_component===0 && s.accepted_prefix_native_runs===0
    && !code.includes("auxiliary-products") && !code.includes("prior_native_cost"));
  check("Current compact/execution authority remains unbound",
    s.future_compact_authority===null && s.future_current_execution===null
    && ["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name",
        "root_input_review","whole_compact_carrier_custody","input_root","runtime_root",
        "whole_current_carrier_custody"].every(k=>b[k]===null)
    && ["source_commit","base_commit","run_id","job_id","attempt","artifact_id","archive_record",
        "selection_record","primary_binding_record","selected_files","archive_files","primary_artifact_id",
        "primary_archive_record","root_custody_review"].every(k=>b.compact_parent[k]===null));
  check("Inactive template cannot pass the hosted binding guard",
    b.state!=="ROOT_BOUND_AUTHENTICATED_COMPACT25_FOR_K1_FOUNDATION_PAIR"
    && code.includes('binding["state"] == "ROOT_BOUND_AUTHENTICATED_COMPACT25_FOR_K1_FOUNDATION_PAIR"')
    && code.includes('os.environ.get("GITHUB_SHA") == binding["source_commit"]')
    && main.indexOf("check_binding(binding, spec)")<main.indexOf("prepared = CompactInput(spec, binding)"));
  check("Exact10 repository runtime inputs and final read closure",
    equal(closure.required_component_paths,idx.runtime_files)
    && equal(contract.runtime_files,idx.runtime_files)
    && closure.component_files===10 && new Set(idx.runtime_files).size===10
    && idx.runtime_files.every(p=>f[p]));
  const publicationBodies={...f,
    "Inverse.json":a.inverse,
    "verify_k1_foundation_pair.js":input.author_verifier,
    "AuthorInput.json":input.author_input,"AuthorChecks.json":input.author_checks,
    "Contract.json":input.contract,"AuthorReview.json":input.author_review};
  check("Complete27 publication payloads plus index have exact path and byte bindings",
    Object.keys(publicationBodies).length===27 && idx.publication.length===27
    && idx.publication_payload_count===27 && idx.publication_file_count===28
    && new Set(idx.publication.map(r=>r.path)).size===27
    && idx.publication.every(r=>r.path===idx.directory+"/"+r.relative_path
      && publicationBodies[r.relative_path] && matches(publicationBodies[r.relative_path].raw,r)));
  check("Publication list includes only the exact27 payloads and index",
    equal(idx.publication_paths,[...idx.publication.map(r=>r.path),idx.directory+"/INDEX.json"])
    && idx.index_path===idx.directory+"/INDEX.json");
  check("Contract denies current native acceptance and host inclusion",
    Object.values(contract.current_authority).every(v=>v===null)
    && contract.host_included===false && api.entry.host_included===false && api.entry.workflow_included===false
    && authorReview.independent_component_review===null && authorReview.open_defects.length===0);
  return {
    schema:"p196-k1-foundation-pair-independent-checks-v1",
    status:"PASS_SOURCE_ONLY_INACTIVE_COMPONENT",
    count:checks.length,
    selected:{controller:pin(f["k1_foundation_pair.py"].record),scope:pin(f["scope.json"].record),binding:pin(f["run-binding.inactive.json"].record)},
    counts, inverse_counts:inv.counts,
    author_reproduction:{status:"EXACT_ONCE_PREVIOUSLY_PERFORMED",checks:198,reexecuted_by_this_verifier:0},
    reused_combined_audit:{checks:117,rerun:0,receipt:"1b779ad29abf67e028ef493e558e068e2ae7811e"},
    checks, open_defects:[],
    actions:{provider:0,originals:0,python_ast:0,python_runtime:0,lean:0,native:0,refs:0,
      source_mutations:0,audit_mutations:0,old_proof_suites:0,old_baseline_suites:0,combined_audit_117_suite:0},
    qualification:"Complete focused source/interface/inverse review of the new K1 component. The inherited generic baseline was authored by this reviewer and is reused with that authorship disclosed. Original proof and combined-audit reviews are retained without rerun. No host, execution or native admission is claimed."
  };
}
