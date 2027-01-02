function replayQuietGapCurrent18(bank,H){
const e=bank.texts,parse=k=>JSON.parse(e[k].text);
const assignment=Function(e.assignment_parser.text+";return assignment;")();
const build=Function(e.controller_generator.text+";return buildQuietGapController;")();
const generated=build(e.padding_controller.text,e.current24_controller.text,parse("generator_input"),assignment);
if(generated.controller!==e.controller.text)throw Error("Controller regeneration differs");
if(JSON.stringify(generated.operations)!==JSON.stringify(parse("delta").operations))throw Error("Exact sequential delta regeneration differs");
const map=parse("input_map"),inputs={texts:Object.fromEntries(Object.keys(map.current).map(k=>[k,e[k]]))};
const check=Function(e.control_checker.text+";return checkQuietGapCurrent18;")();
const actual=check(inputs,H,assignment),actualText=JSON.stringify(actual,null,2)+"\n";
if(actualText!==e.control_checks.text)throw Error("Actual record/integration output differs");
const render=Function(e.renderer.text+";return renderQuietGapParentAuthority;")();
const typed=Function(e.typed_checker.text+";return checkQuietGapOneTyped;")();
const result=typed({manifest:parse("manifest"),catalog:parse("catalog"),catalog_text:e.catalog.text,providers:parse("providers"),provider_text:e.providers.text,root_file_creation_authority:generated.functions.root_file_creation_authority},H,render);
if(JSON.stringify(result,null,2)+"\n"!==e.typed_checks.text)throw Error("Typed fixture output differs");
return{schema:"P196_QUIET_GAP_CURRENT18_REPRODUCTION_V1",status:"PASS_BYTE_EXACT",controller:H(generated.controller),actual_checks:actual.check_count,typed_checks:result.check_count,typed_rejections:result.negative_count,exact_inverse_spans:generated.operations.length,Python_executed:false,native_processes:0,source_claims:0};
}
