(function deriveFourteenNativeWrapper(baseline,G){
 const groups=[
  {label:"module_docstring_subject",before:"Native invocation for PhaseNineSeventh and two endpoints from the exact admitted Sixth-on-Carry625 forest; all accepted modules are input only.",after:"Native invocation for FourteenSeventhBoundary and two explicit-inlet endpoints from the exact admitted Sixth-on-Carry625 forest; all accepted modules are input only."},
  {label:"one_exact_target_module",before:"P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile",after:"P196.NeutralNineCap.EightBulkFourteenSeventhBoundary"},
  {label:"fixed_wrapper_plan_schema",before:"e8-hosted-native-fixed-carry625-phase-nine-seventh-wrapper-plan-v1",after:"e8-hosted-native-fixed-carry625-fourteen-seventh-boundary-wrapper-plan-v1"}
 ];
 const regions=[];
 for(const g of groups){let at=baseline.indexOf(g.before);if(at<0||baseline.indexOf(g.before,at+g.before.length)>=0)throw Error("Non-unique literal: "+g.label);regions.push({...g,start_utf16:at,end_utf16:at+g.before.length});}
 regions.sort((a,b)=>a.start_utf16-b.start_utf16);
 let current="",p=0,shift=0;
 for(const r of regions){current+=baseline.slice(p,r.start_utf16)+r.after;p=r.end_utf16;r.current_start_utf16=r.start_utf16+shift;r.current_end_utf16=r.current_start_utf16+r.after.length;shift+=r.after.length-r.before.length;}
 current+=baseline.slice(p);let reverse=current;
 for(const r of [...regions].reverse())reverse=reverse.slice(0,r.current_start_utf16)+r.before+reverse.slice(r.current_end_utf16);
 if(reverse!==baseline)throw Error("Wrapper inverse");
 return {text:current,pin:G.textPin(current),inverse:{schema:"p196.fourteen-boundary-native01-wrapper-exact-inverse.v1",baseline:G.textPin(baseline),current:G.textPin(current),groups,regions,forward_exact:true,reverse_exact:true,function_logic_changed:false,only_function_body_literal_change:"common fixed schema string",constant_changes:["TARGET_ORDER"],source_proof_changes:0}};
})