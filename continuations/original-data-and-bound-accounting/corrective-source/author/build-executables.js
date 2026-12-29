return function(H,old){
const parentBefore="682d49d01b369983335b0ed353319161e884b9f0",parentAfter="df915165d96cb9f0f39d7d705868be5cacb805ff";
const records={},pairs=[];
function edit(path,changes){const before=old[path];if(!before)throw Error("Missing predecessor "+path);let text=before.text;const forward=[];
 for(const [needle,replacement,count] of changes){if(text.split(needle).length-1!==count)throw Error("Unexpected occurrence count "+path+" "+needle);for(let i=0;i<count;i++){const at=text.indexOf(needle);forward.push({at:H.utf8(text.slice(0,at)).length,old_text:needle,new_text:replacement});text=text.slice(0,at)+replacement+text.slice(at+needle.length);}}
 const r={identity:H.pin(text),text};records[path]=r;pairs.push({path,before:{identity:before.identity,complete_utf8:before.text},after:{identity:r.identity,complete_utf8:r.text},forward,inverse:forward.slice().reverse().map(s=>({at:s.at,old_text:s.new_text,new_text:s.old_text}))});return r;
}
edit("source/collect_native_zip.py",[['PARENT = "'+parentBefore+'"','PARENT = "'+parentAfter+'"',1]]);
edit("source/test_original_custody.py",[['self.assertEqual(C.PARENT, "'+parentBefore+'")','self.assertEqual(C.PARENT, "'+parentAfter+'")',1]]);
const anchor='          ast.parse((base / "controls/test_original_custody.py").read_text("utf-8"))\n';
const added=[
'          # Validate the real enabled request before fixtures, claim construction or network access.',
'          spec = importlib.util.spec_from_file_location("p196_custody_input_preflight", base / "controls/collect_native_zip.py")',
'          assert spec is not None and spec.loader is not None',
'          preflight = importlib.util.module_from_spec(spec)',
'          spec.loader.exec_module(preflight)',
'          preflight.bind_input(request)',
'          assert preflight.INPUT == subject',
'          assert preflight.BRANCH == request["branch"] and preflight.PARENT == request["control_parent"]',
'          review = json.loads((base / "controls/independent-source-review.json").read_bytes())',
'          assert preflight.identity(preflight.encode(preflight.INPUT)) == review["subject"]["input"]',
''
].join("\n");
const changes=[
 [parentBefore,parentAfter,2],
 ["current-native-producer-Root-source","current-native-producer-root-source",1],
 ["          python3 - <<'PY'","          python3 -I -B - <<'PY'",1],
 ["          import ast, hashlib, json","          import ast, hashlib, importlib.util, json",1],
 [anchor,anchor+added,1],
 ['print("source/hash/AST/request preflight passed; supplemental ZIP calls still zero; prior1ZIP1LOG remains closed")','print("source/hash/AST/request/bind_input preflight passed; supplemental ZIP calls still zero; prior1ZIP1LOG and failed zero-request supplemental attempt remain closed")',1]
];
edit("source/original-evidence-custody.yml",changes);
edit("derived/exact-terminal-workflow.yml",changes);
edit("templates/input.json",[["current-native-producer-Root-source","current-native-producer-root-source",1]]);
edit("templates/request.json",[[parentBefore,parentAfter,1],["current-native-producer-Root-source","current-native-producer-root-source",1]]);
return {schema:"p196.supplemental-preclaim-repair.executable-build.v1",records,pairs,parentBefore,parentAfter,unchanged_fixture_names:22,unchanged_fixture_methods:21,changed_fixture_method:"test_08_exact_repository_original_and_publication_scope",helper_function_bodies_unchanged:true,actual_Python:null};
};