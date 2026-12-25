"""Reconstruct a narrow exact337 metadata adapter from approved328 bytes; no intake execution."""
from pathlib import Path
import ast,difflib,hashlib,json,re
HERE=Path(__file__).resolve().parent
OUT=HERE/"frozen"
BASE=HERE/"recovered_increment/original_artifact/published_intake"
META=HERE/"recovered_increment/original_artifact"
sha=lambda b:hashlib.sha256(b).hexdigest()
enc=lambda x:(json.dumps(x,indent=2,sort_keys=True)+"\n").encode()
def load(p):return json.loads(p.read_bytes())
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 assert not p.exists(),str(p)
 p.write_bytes(b)
def main():
 before=(BASE/"intake_reuse328.py").read_bytes()
 assert sha(before)=="66b958d6858a6743a1d4b74bad1aaecefd167275cebbda03e901cc292550d506"
 config=load(OUT/"cohort_binding.json");core=load(OUT/"accepted337_core.json")
 tree=load(META/"published_controls/source_tree_binding.json");manifest=load(META/"evidence/target_manifest.json")
 peer=load(OUT/"supplemental_git_evidence/review.json")
 s=before.decode();changes=[]
 def replace(a,b,count=None):
  nonlocal s
  n=s.count(a);assert n and (count is None or n==count),(a,n,count)
  s=s.replace(a,b);changes.append({"before":a,"after":b,"occurrences":n})
 numbers={321:328,328:337,24:25,54:57,7:9,13:20,110:121,867259:1079639,149:194,1566:1767,132:146,345:353,266:322}
 rx=r"(?<![A-Za-z0-9_])(?:"+"|".join(map(str,numbers))+r")(?![A-Za-z0-9_])"
 s=re.sub(rx,lambda m:str(numbers[int(m.group())]),s)
 changes.append({"operation":"simultaneous_numeric_literals","mapping":numbers})
 tokens={"CORE328":"CORE337","CORE321":"CORE328","core328":"core337","core321":"core328","BASE321":"BASE328","base321":"base328","prior321":"prior328","intake_reuse328":"intake_reuse337","intake_reuse321":"intake_reuse328","accepted328":"accepted337","accepted321":"accepted328","Accepted328":"Accepted337","exact328":"exact337","exact321":"exact328","Exact328":"Exact337","EXACT328":"EXACT337","Original321":"Original328","Original328":"Original337","original321":"original328","completion21":"completion22","completion20":"completion21"}
 rx="|".join(re.escape(k) for k in sorted(tokens,key=len,reverse=True));s=re.sub(rx,lambda m:tokens[m.group()],s)
 changes.append({"operation":"simultaneous_identifiers_and_cohort_labels","mapping":tokens})
 old_constants={n.targets[0].id:ast.literal_eval(n.value) for n in ast.parse(before).body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and isinstance(n.value,ast.Constant)}
 constants={"CONFIG_SHA":sha((OUT/"cohort_binding.json").read_bytes()),"CORE337_SHA":sha((OUT/"accepted337_core.json").read_bytes()),"BASE328_ADAPTER_SHA":sha(before),"GATE_SHA":core["original_gate_receipt_sha256"],"ARTIFACT_ID":config["artifact"]["id"],"ARTIFACT_BYTES":config["artifact"]["bytes"],"ARTIFACT_SHA":config["artifact"]["sha256"],"ORIGINAL_BINDINGS_SHA":sha((OUT/"completion22_original_bindings.json").read_bytes()),"PARSER_RELATIVE":"prior328/"+old_constants["PARSER_RELATIVE"],"BUILDER_RELATIVE":"prior328/"+old_constants["BUILDER_RELATIVE"]}
 for name,value in constants.items():
  matches=re.findall(r"^"+name+r" = .*$",s,re.M);assert len(matches)==1,name
  replace(matches[0],name+" = "+repr(value),1)
 replace("51691953119","51696466392",1);replace("159792279434","159807220276",1)
 replace("e1fe58899e008696f4accfb2540d50db897e2976",config["source_commit"],1)
 replace("(25, 57, 9, 20, 5, 12)","(25, 57, 9, 20, 5, 11)",1)
 replace("ALL110_EXACT_ACTUAL_TREE_BINDINGS_PASS","ALL121_EXACT_ACTUAL_TREE_BINDINGS_PASS",1)
 replace("complete110","complete121",1)
 for old,key in [("4fd75f63073c6c05d5c21f476bbfd037f7f79572","source_commit"),("6953ba2fcf0877a0b65f4c033b3af46681d102c4","actual_tree"),("1eb3dda4ab00b9e60a1a86bacf7422e6e7144dc2","sole_parent"),("9f69904567c477fe7953bceceaf8db4d2be063b1","base_tree")]:replace(old,tree[key],1)
 replace('tree["new_registry_roots"] == 4','tree["new_registry_roots"] == 7',2)
 old_roots="""                "P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenPhaseNinePairs",
                "P196.UniformCapLeftTailDynamics.RootEightClosingSixSeventeenSeventh",
                "P196.UniformCapLeftTailDynamics.RootEightClosingSixTwelveExclusion",
                "P196.UniformCapLeftTailDynamics.RootEightFifthOneExclusion" """
 old_roots=old_roots.rstrip()
 roots=sorted({r["module"] for r in manifest["targets"]}-{d for r in manifest["targets"] for d in r["imports"]})
 assert len(roots)==7
 replace(old_roots,",\n".join("                "+json.dumps(r) for r in roots),1)
 replace('["completion21"]["new_original_passes"] == 10','["completion21"]["new_original_passes"] == 7',1)
 replace('["completion21"]["new_original_endpoint_audits"] == 20','["completion21"]["new_original_endpoint_audits"] == 13',1)
 replace('["completion21"]["previous_accepted_count"] == 311','["completion21"]["previous_accepted_count"] == 321',1)
 replace("len(control_members) == 11","len(control_members) == 14",1)
 replace('sum(member.startswith("published_controls/preflight_history/") for member in control_members) == 0','sum(member.startswith("published_controls/preflight_history/") for member in control_members) == 3',1)
 a=s.index('    wp = wrapper["pins"]\n');b=s.index('    origin = json_pin(',a)
 old_wrapper=s[a:b]
 new_wrapper="""    actual_tree = json_pin(HERE/"supplemental_git_evidence/actual_tree_binding.json",
        CONFIG["supplemental_git_files"]["supplemental_git_evidence/actual_tree_binding.json"]["sha256"])
    actual_files = {r["path"]:r for r in actual_tree["actual_files"]}
    required_actual = {
        ".github/workflows/ffba-completion22.yml":file_pin("original_workflow.yml"),
        "research/checkpoints/ffba-left-tail-verified52/completion22-hosted-20261224/completion22_runner.py":file_pin("original_controller.py"),
        "research/checkpoints/ffba-left-tail-verified52/completion22-hosted-20261224/control_manifest.json":file_pin("original_control_manifest.json"),
        "research/checkpoints/ffba-left-tail-verified52/completion22-hosted-20261224/validate_static.py":file_pin("original_hosted_validator.py"),
        "research/checkpoints/ffba-left-tail-verified52/completion22-hosted-20261224/source_tree_binding.json":file_pin("source_tree_binding.json"),
        "research/checkpoints/ffba-left-tail-verified52/completion22-hosted-20261224/source_interface_review.json":file_pin("source_interface_review.json"),
        "research/checkpoints/ffba-left-tail-verified52/accepted328-intake-controls-20261224/accepted328_core.json":CORE328_SHA,
        "research/checkpoints/ffba-left-tail-verified52/accepted328-intake-controls-20261224/intake_reuse328.py":BASE328_ADAPTER_SHA}
    require(wrapper["status"] == "PASS_STATIC_SOURCE_CONTROL_AND_NATIVE_DATA_VALIDATION"
            and wrapper["candidate_commit"] == "197d9ed23297bcbbcef7647f32ad26e2bee2380f"
            and wrapper["candidate_tree"] == "9a5d0967685e88556bb1a78c4ad03882633d12bf"
            and wrapper["controller_sha256"] == file_pin("original_controller.py")
            and wrapper["workflow_sha256"] == file_pin("original_workflow.yml")
            and wrapper["control_manifest_sha256"] == file_pin("original_control_manifest.json")
            and wrapper["validator_sha256"] == file_pin("original_hosted_validator.py")
            and (wrapper["scope"]["accepted_pairs_reused"], wrapper["scope"]["new_modules"],
                 wrapper["scope"]["new_endpoint_audits"], wrapper["scope"]["accepted_direct_dependency_tuples"],
                 wrapper["scope"]["new_registry_roots"], wrapper["scope"]["pinned_input_files"],
                 wrapper["scope"]["source_files"], wrapper["scope"]["intake_files"])
                == (328, 25, 57, 30, 7, 322, 121, 194)
            and wrapper["local_validator_exit_code"] == 0
            and wrapper["blocked_process_or_network_attempts"] == 0
            and actual_tree["status"] == "PASS_CURRENT_IMMUTABLE_TREE_AND_NATIVE_BYTES"
            and actual_tree["candidate_commit"] == wrapper["candidate_commit"]
            and actual_tree["actual_tree"] == wrapper["candidate_tree"]
            and actual_tree["all_actual_files_bound"] == len(actual_files) == 330
            and all(actual_files.get(path, {}).get("sha256") == wanted
                    and actual_files[path]["mode"] == "100644" for path, wanted in required_actual.items())
            and controls["schema"] == "p196-exact328-completion22-controls/v1"
            and controls["blocking_hosted_static_validation"] is True
            and controls["hosted_static_validator_sha256"] == file_pin("original_hosted_validator.py")
            and (controls["accepted_pairs"], controls["new_modules"], controls["new_endpoint_audits"])
                == (328, 25, 57), "Original supplemental wrapper/control review differs")
"""
 replace(old_wrapper,new_wrapper,1)
 replace('"original_failed_targets_preserved":5, "original_blocked_targets_preserved":12','"original_failed_targets_preserved":5, "original_blocked_targets_preserved":11',1)
 replace('"preserved_current_control_files":11, "preserved_preflight_history_files":0','"preserved_current_control_files":14, "preserved_preflight_history_files":3',1)
 replace('"supplemental_git_activation_files":12','"supplemental_git_activation_files":19',1)
 ast.parse(s)
 assert '"intake_reuse337.py":sha(__file__)' in s and '"intake_reuse328.py":sha(__file__)' not in s
 assert "prior328/prior321/prior311/" in s
 put(OUT/"intake_reuse337.py",s.encode())
 put(HERE/"reconstructed_adapter.diff","".join(difflib.unified_diff(before.decode().splitlines(True),s.splitlines(True),fromfile="approved328_66b958d6",tofile="reconstructed337")).encode())
 put(HERE/"reconstructed_replacements.json",enc(changes))
 result={"schema":"p196-accepted337-reconstructed-adapter/v1","status":"SOURCE_RENDERED_AST_PARSED_METADATA_RUNTIME_NOT_REPEATED","baseline_adapter_sha256":sha(before),"adapter_sha256":sha(s.encode()),"adapter_bytes":len(s.encode()),"config_sha256":constants["CONFIG_SHA"],"core_sha256":constants["CORE337_SHA"],"bindings_sha256":constants["ORIGINAL_BINDINGS_SHA"],"parser_relative":constants["PARSER_RELATIVE"],"builder_relative":constants["BUILDER_RELATIVE"],"preoutage_adapter_sha256":"3ad2a2d932e62166581168017e267adbffa0cf3d784a1ec7740350e110fcb06c","exact_preoutage_adapter_reconstructed":sha(s.encode())=="3ad2a2d932e62166581168017e267adbffa0cf3d784a1ec7740350e110fcb06c","prepare_calls":0,"read_intake_calls":0,"accepted_rows_calls":0,"intake_fields_calls":0,"compiler_calls":0,"checker_calls":0,"queries":0}
 put(HERE/"reconstructed_rendered.json",enc(result));print(json.dumps(result,indent=2))
if __name__=="__main__":main()
