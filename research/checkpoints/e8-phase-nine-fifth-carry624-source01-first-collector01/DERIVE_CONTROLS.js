function deriveFifthCollector(oldSource, oldWorkflow, config, pin) {
"use strict";
const source_groups=[],workflow_groups=[];
function replace(text,groups,id,before,after,count) {
const pos=(s,t)=>{const r=[];for(let i=0;(i=s.indexOf(t,i))>=0;i+=t.length)r.push(i);return r;};
const at=pos(text,before);if(at.length!==count)throw Error(id+" forward occurrence count");
const out=text.split(before).join(after),back=pos(out,after);if(back.length!==count)throw Error(id+" reverse occurrence count");
groups.push({id,before,after,count,old_positions_utf16:at,new_positions_utf16:back,whole_before:pin(text),whole_after:pin(out)});
return out;
}
let s=oldSource;
s=replace(s,source_groups,"description",'"""Preserve exact successful PrefixClock Crop623 SOURCE01 preparation artifacts as immutable Git objects only."""','"""Preserve exact successful Phase-nine Fifth Carry624 SOURCE01 preparation artifacts as immutable Git objects only."""',1);
s=replace(s,source_groups,"collector_identity","e8-prefix-clock-crop623-source01-first-collector01",config.slug,3);
s=replace(s,source_groups,"producer_run","ORIGINAL_RUN = 52177884080","ORIGINAL_RUN = "+config.producer.run,1);
s=replace(s,source_groups,"producer_job","ORIGINAL_JOB = 161348171619","ORIGINAL_JOB = "+config.producer.job,1);
s=replace(s,source_groups,"producer_head",'ORIGINAL_HEAD = "8d179bdb1a6bafc63f926a0f25d8b027e798a494"','ORIGINAL_HEAD = "'+config.producer.head+'"',1);
const before='EXPECTED = {\n    18004361506: (9049792, "0ed40ee24bab5839d22f15f17af1641fd65b6c2daf26e50e1db6bd7222541b6c", "original_output"),\n    18002914529: (490, "134f7485b3143b5f377b5742d2e26ba6f272ee0419374fb4b95429f4da2f1bc5", "original_upload_receipt"),\n}';
const after="EXPECTED = {\n"+config.selected_originals.map(a=>'    '+a.id+': ('+a.bytes+', "'+a.sha256+'", "'+a.label+'"),').join("\n")+"\n}";
s=replace(s,source_groups,"exact_two_artifacts",before,after,1);
s=replace(s,source_groups,"output_prefix",'PREFIX = "reports/research/EightPrefixClockCrop623Source01/52177884080"','PREFIX = "'+config.output_prefix+'"',1);
s=replace(s,source_groups,"producer_branch",'assert original["head_branch"] == "research/e8-prefix-clock-crop623-source-prepare01"','assert original["head_branch"] == "'+config.producer.branch+'"',1);
s=replace(s,source_groups,"producer_workflow",'assert original["path"] == ".github/workflows/research-e8-prefix-clock-crop623-source-prepare01.yml"','assert original["path"] == "'+config.producer.workflow+'"',1);
s=replace(s,source_groups,"explicit_receipt_first_order","        for aid in sorted(EXPECTED):","        for aid in ("+config.acquisition_order.join(", ")+"):",1);
let w=oldWorkflow;const p=pin(s);
w=replace(w,workflow_groups,"description","name: E8 immutable original successful PrefixClock Crop623 SOURCE01 publication","name: E8 immutable original successful Phase-nine Fifth Carry624 SOURCE01 publication",1);
w=replace(w,workflow_groups,"collector_identity","e8-prefix-clock-crop623-source01-first-collector01",config.slug,7);
w=replace(w,workflow_groups,"publisher_control_path","e8_prefix_clock_crop623_source01_first_collector01_v1","e8_phase_nine_fifth_carry624_source01_first_collector01_v1",4);
w=replace(w,workflow_groups,"publisher_bytes","assert p.stat().st_size == 15195","assert p.stat().st_size == "+p.bytes,1);
w=replace(w,workflow_groups,"publisher_digest","ab98a08c4ca8506acdd617851466746f274d3f8811a05bfef046c9c0c4d70294",p.sha256,1);
function undo(text,groups){let z=text;for(const g of [...groups].reverse()){if(z.split(g.after).length-1!==g.count)throw Error("Reverse count "+g.id);z=z.split(g.after).join(g.before);}return z;}
if(undo(s,source_groups)!==oldSource||undo(w,workflow_groups)!==oldWorkflow)throw Error("Complete reverse failed");
return{publisher:s,workflow:w,publisher_pin:p,workflow_pin:pin(w),source_groups,workflow_groups,complete_inverse:true};
}
