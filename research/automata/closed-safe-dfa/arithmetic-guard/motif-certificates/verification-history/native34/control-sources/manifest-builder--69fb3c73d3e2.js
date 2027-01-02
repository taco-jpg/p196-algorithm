function buildNative34Manifest(d,H){
 const verified=validateNative33ZeroEntry(d,H),old=d.prior_manifest.data,m=JSON.parse(JSON.stringify(old));
 m.schema="P196_FINITE196_NATIVE34_MANIFEST_V1";
 m.status="FIXED_SAME_UNENTERED_SOURCES_READY_FOR_DISTINCT_CONTROL_REVIEW";
 m.checkpoint_root="research/checkpoints/494839-finite196-native34";
 m.workflow_path=".github/workflows/research-494839-finite196-native34-once.yml";
 m.activation_path=m.checkpoint_root+"/ACTIVATE.json";
 Object.assign(m.baseline,{
  native33_zero_entry_closure:d.zero33.pin,
  native33_zero_entry_failure:d.failure33.pin,
  native33_zero_entry_result:d.result33.pin,
  native33_zero_entry_inventory:d.inventory33.pin,
  native33_zero_entry_original_manifest:d.prior_manifest.pin,
  native33_zero_entry_original_controller:d.prior_controller.pin,
  native33_zero_entry_original_log_receipt:d.log_receipt33.pin
 });
 m.native33_zero_entry_history={closure:d.zero33.pin,original_origin:d.zero33.data.origin,source_dispositions:d.zero33.data.source_dispositions,execution:d.zero33.data.execution,unchanged_authority:verified.authority,new_adoption_created:false,old_original_route:"CLOSED_NO_REENTRY",normal_observer_invoked:false};
 m.qualification=old.qualification+" Native33 is separately closed with three preserved pre-source controller-failure members, zero runtime installations, zero provider restores or compiler/source/type entries, one original log request and no observer/adopter or new adoption. The same five sources and all full public types remain literal and unconsumed. Native34 is a fresh Root-owned activation identity; it repairs only the measured outer custody key prior185 to prior189 while retaining the nested historical prior185. Actual192/current1125 and every earlier authority/history remain unchanged.";
 return m;
}
