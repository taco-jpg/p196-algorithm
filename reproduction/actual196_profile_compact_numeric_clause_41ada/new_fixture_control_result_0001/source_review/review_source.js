function reviewNumericFixtureSource(raw, treeRows, shaText) {
 const checks=[],failures=[];
 const ck=(name,ok,detail)=>{checks.push({name,pass:ok===true,...(detail?{detail}: {})});if(ok!==true)failures.push(name);};
 const M=JSON.parse(raw.manifest),request=JSON.parse(raw.request),scope=JSON.parse(raw.scope),table=JSON.parse(raw.table),program=raw.program,adapter=raw["profile_compact_numeric_clause_adapter.py"],route=raw["profile_rc_route_projection_adapter.py"],incoming=raw["incoming_profile_adapter.py"],narrow=raw["inactive_profile_adapter.py"];
 const names={"run_controls.py":"program","scope.json":"scope","review_request.json":"request","quotient_table.json":"table"};
 for(const row of M.files){const key=names[row.path]||row.path.replace(/^subjects\//,""),bytes=raw[key],t=treeRows.find(r=>r.path===row.path);ck("Raw/tree identity "+row.path,typeof bytes==="string"&&shaText(bytes).sha256===row.sha256&&shaText(bytes).bytes===row.bytes&&!!t&&t.git_blob===row.git_blob&&t.bytes===row.bytes);}
 ck("Nine source files",treeRows.length===9&&M.files.length===8);
 ck("Program exact review pin",request.source_sha256===shaText(program).sha256&&request.source_bytes===18755&&request.execution_authorized===false);
 ck("Adapter exact scope pin",request.adapter_sha256===shaText(adapter).sha256&&scope.adapter_sha256===request.adapter_sha256);
 ck("Control source-only scope",scope.actual_invocation===null&&scope.actual_receipt===null&&scope.actual_review===null&&scope.native_enablement===null&&scope.no_full_cnf_claim===true);
 const pinBlock=program.slice(program.indexOf("PINS = {"),program.indexOf("\nTABLE_SHA"));
 const pinEntries=[...pinBlock.matchAll(/"([a-z_]+)": "([a-f0-9]{64})"/g)];
 ck("Four ordered exercised modules",JSON.stringify(pinEntries.map(m=>m[1]))===JSON.stringify(["incoming_profile_adapter","inactive_profile_adapter","profile_rc_route_projection_adapter","profile_compact_numeric_clause_adapter"]));
 for(const m of pinEntries)ck("Exercised module literal pin "+m[1],shaText(raw[m[1]+".py"]).sha256===m[2]);
 ck("Exact literal table",shaText(raw.table).sha256==="5e9c14b492a16b80a4c7d0986a521830fd4db3e810a9035dfaefc9bdb64aff86"&&shaText(raw.table).bytes===74692);
 ck("Table representatives",table.representative_map.length===45&&table.representatives.length===27&&new Set(table.representatives).size===27&&JSON.stringify([...new Set(table.representative_map)].sort((a,b)=>a-b))===JSON.stringify(table.representatives));
 ck("Literal table counts",table.routes.length===314&&table.applications.length===248&&table.source_groups.length===38&&table.target_inputs.length===62&&table.counts.quotient_arcs===503);
 for(let i=0;i<table.routes.length;i++){const row=table.routes[i],pair=row[0],app=row[1];ck("Literal route row shape "+i,Array.isArray(pair)&&pair.length===2&&Array.isArray(app)&&app.length===2&&table.representatives.includes(pair[0])&&Number.isInteger(pair[1])&&pair[1]>=0&&pair[1]<19&&Array.isArray(app[0])&&app[0].length>0&&app[0].every(x=>Number.isInteger(x)&&table.representatives.includes(x))&&new Set(app[0]).size===app[0].length&&Number.isInteger(app[1])&&app[1]>=0&&app[1]<19);}
 function block(s,name){const re=new RegExp("^def "+name+"\\(","m"),m=re.exec(s);if(!m)return null;const tail=s.slice(m.index),next=/\n(?:def |class |if __name__)/.exec(tail);return next?tail.slice(0,next.index):tail;}
 function imports(s){return s.split("\n").filter(x=>/^(?:import|from) /.test(x));}
 ck("No execution import",imports(program).every(x=>/^(?:import (argparse|hashlib|importlib\.util|json|sys|tempfile|types)|from pathlib import Path)$/.test(x)));
 ck("Unused parent stubs raise",program.includes('class UnusedParent(types.ModuleType):\n    def __getattr__(self, name):\n        raise AssertionError("Unused parent accessed: " + self.__name__ + "." + name)'));
 ck("Unused parent names exact",program.includes('for name in ("inactive_tail_adapter", "reachable_cutoff_adapter"):\n        need(name not in sys.modules, "Fresh unused parent stub")\n        sys.modules[name] = UnusedParent(name)'));
 ck("Hash checks before import",program.indexOf('need(sha(before[name]) == expected')<program.indexOf("spec.loader.exec_module(module)")&&program.includes('need(name not in sys.modules, "Fresh exercised module: " + name)'));
 ck("Only pinned import loop",program.includes("for name in PINS:\n        spec = importlib.util.spec_from_file_location(name, directory / (name + \".py\"))"));
 ck("Regular fixed table and sources",program.includes('not table_path.is_symlink()')&&program.includes('not path.is_symlink()')&&program.includes('len(raw_table) == 74692'));
 ck("Module identity closure",program.includes('adapter.route is modules["profile_rc_route_projection_adapter"]')&&program.includes('adapter.route.narrow is modules["inactive_profile_adapter"]')&&program.includes('adapter.route.profile is modules["incoming_profile_adapter"]')&&adapter.includes('route.narrow.profile is route.profile'));
 ck("Expected record avoids unused stubs",!/\b(?:tail|reachable)\./.test(block(narrow,"expected_profile_record")));
 for(const name of ["_frozen_routes","_reference","_check_closed","propose_closed_cells","prepare_compact_transition_clause"]){
  const b=block(adapter,name);ck("Reachable function "+name,!!b);
  ck("No forbidden reachable subject call "+name,!!b&&!/\b(?:subprocess|os\.system|requests|urllib|solve|census)\b|\b(?:learner\.d|learner\.clause|learner\.ids\.id)\s*\(/.test(b.replace(/"""[\s\S]*?"""/g,"")));
 }
 ck("Pure native index function",!/\b(?:folded|tail|reachable|learner)\./.test(block(route,"native_index")));
 ck("Fixed data entry calls only",JSON.stringify([...new Set([...program.matchAll(/\badapter((?:\.[a-z_]+)+)\s*\(/g)].map(m=>m[1]))].sort())===JSON.stringify([".append_compact_transition_clause_once",".prepare_compact_transition_clause",".propose_closed_cells",".route.narrow.expected_profile_record",".route.native_index"].sort()));
 ck("No old emission controls",!/\b(?:add_source_union_closure|add_inactive_profile_guards|add_profile_rc_route_projection|folded\.states|folded\.step|solver\.|subprocess\.|os\.system|exec|eval)\s*\(/.test(program));
 ck("Failing ID allocator",program.includes('self.allocation_calls += 1\n        raise AssertionError("ID allocation attempted")'));
 ck("Failing learner methods",program.includes('raise AssertionError("Native learner.d attempted")')&&program.includes('raise AssertionError("Clause append attempted")'));
 ck("Purity finally every prepare",program.includes('before = snapshot(learner)\n        try:\n            return adapter.prepare_compact_transition_clause(learner, path, **kwargs)\n        finally:\n            unchanged(learner, before)'));
 ck("Snapshot complete claimed mutable state",program.includes('tuple(learner.ids.obj2id.items())')&&program.includes('tuple(tuple(c) for c in learner.cnf)')&&program.includes('for name in MARKERS')&&program.includes('learner.ids.allocation_calls == learner.append_calls == learner.d_calls == 0'));
 ck("N36 fixed existing domain",program.includes('keys = [("d", a, l, b) for a in range(36) for l in range(19) for b in range(36)]')&&program.includes('for i in reps for a in range(36) for b in range(36)')&&19*36*36+27*36*36===59616);
 ck("Asymmetric pivot and reference",program.includes('pivot = [1, 35, 34]')&&program.includes('pivot_key = ("Rc", 35, 34, native_state(1))')&&program.includes('delta = [[0]*19 for _ in range(36)]'));
 ck("Exact clause literal order",program.includes('selected_keys = [pivot_key] + [("d", a, l, 0) for a in range(36) for l in range(19)]')&&program.includes('prepared["clause"] == [-value for value in selected_ids]')&&1+19*36===685);
 ck("Bit flips tied to proven negative clause",program.indexOf('prepared["clause"] == [-value for value in selected_ids]')<program.indexOf("for j in range(685)")&&program.includes("need(all(selected_values)")&&program.includes("flipped[j] = False"));
 ck("Synchronous producer oracle",program.includes("for _ in range(27*n*n + 1)")&&program.includes("nxt = set(cells)")&&program.includes("if any((source, a, b) in cells for source in sources):")&&program.includes("nxt.add((target, delta[a][letter], delta[b][out]))"));
 ck("Four independent small fixtures",program.includes("((1, 0), (2, 1), (3, 1), (3, 2))")&&program.includes("produce(delta) == independent_fixed_point(delta, table)"));
 ck("Nonleast closed superset",program.includes("if [i, a, b] != pivot]")&&program.includes('superset["certificate_cells"] == 27*36*36-1')&&27*36*36-1===34991);
 ck("Seed successor supports omission case",JSON.stringify(table.routes[0])===JSON.stringify([[1,1],[[0,1],2]])&&program.includes("missing = next(c for c in cells if c != [0, 0, 0])"));
 const refusalMessages=[
  ["flags","inherited native block"],["markers","already started"],["wrong size","fixed to original N36"],["wrong seed","unchanged decimal196"],["record","full incoming-profile record differs"],
  ["missing inventory","Incomplete original"],["d coordinate","Malformed transition key"],["Rc representative","canonical native tuple"],["ID domain","distinct positive"],["pivot model","does not make the pivot true"],
  ["delta row","transition domain"],["pivot shape","canonical"],["empty cells","Finite certificate"],["cell ordering","sorted and unique"],["seed","INIT seed"],["pivot certificate","inside the certificate"],["successor","actual canonical native successor"],
  ["transition model","omits an original transition"],["duplicate model","repeats a variable"],["literal","invalid literal"],["one hot","not exactly the supplied one-hot"],
  ["table hash","route bytes differ"],["table link","absent or different"],["module locator","original key/record helper changed"],["append gate","UNBOUND"]
 ];
 for(const [name,message]of refusalMessages)ck("Exact refusal substring "+name,program.includes('"'+message+'"')&&adapter.includes(message));
 ck("Negative controls check ValueError text",program.includes("except ValueError as exc:\n            need(expected in str(exc)")&&program.includes('raise AssertionError("Unexpected acceptance: " + name)'));
 ck("Boolean-as-int mutations reach type guards",program.includes('value = l.ids.obj2id.pop(first)\n        l.ids.obj2id[("d", False, 0, 0)] = value')&&adapter.includes('all(type(v) is int for v in key[1:])')&&adapter.includes('type(value) is int'));
 ck("Asymmetric model mutation preserves key inventory",program.includes('l.ids.obj2id[pivot_key], l.ids.obj2id[other] = l.ids.obj2id[other], l.ids.obj2id[pivot_key]'));
 ck("Only fresh temporary fixture writes",program.includes('with tempfile.TemporaryDirectory(prefix="p196-new-compact-fixture-") as temporary:')&&program.includes('bad = temp / "wrong_table.json"')&&program.includes('altered = temp / (label + "_altered.py")'));
 ck("Three locator overrides restore in finally",program.includes('(("route", adapter.route), ("profile", adapter.route.profile),\n                               ("narrow", adapter.route.narrow))')&&program.includes('finally:\n                module.__file__ = original_file'));
 ck("Source bytes and gate postconditions",program.includes('read_bytes() == before, "Source bytes unchanged"')&&program.includes('sha(Path(table_path).read_bytes()) == TABLE_SHA and adapter.NATIVE_ENABLEMENT is None'));
 const append=block(adapter,"append_compact_transition_clause_once");
 ck("Frozen append rejects before argument access",adapter.includes("NATIVE_ENABLEMENT = None")&&append.indexOf('need(NATIVE_ENABLEMENT is not None')<append.indexOf("prepared = prepare_compact_transition_clause(")&&program.includes("adapter.append_compact_transition_clause_once(None, None, closure_record=None,"));
 ck("No native/full-CNF/Lean acceptance",program.includes('"native_enablement": None')&&program.includes('"full_cnf_equivalence": False')&&program.includes('"Lean_acceptance": None')&&program.includes('"P196": "UNRESOLVED"'));
 ck("Result remains fixture-only",program.includes('"status": "PASS_NEW_COMPACT_ADAPTER_FIXTURE_CONTROLS_ONLY"')&&program.includes('"solver_calls": 0, "old_control_calls": 0, "compiler_calls": 0, "proof_calls": 0'));
 return {schema:"p196-independent-new-compact-numeric-fixture-source-metadata-audit-v1",status:failures.length?"FAIL":"PASS_SOURCE_ONLY",checks:checks.length,failures,results:checks,prospective_counts_if_all_controls_complete:{case_count:69,prepare_calls:61,producer_calls:6,frozen_append_refusal_calls:1,small_synchronous_fixtures:4,native_index_inverse_checks:45,selected_bit_flips:685},actual_controls_executed:false,subject_imports:0,control_calls:0,fixture_calls:0,solver_calls:0,native_calls:0,compiler_calls:0,proof_calls:0,AST_calls:0};
}
