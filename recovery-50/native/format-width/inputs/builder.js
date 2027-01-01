return function(H,R){
const need=(v,m)=>{if(!v)throw Error(m);},pin=x=>H.pin(x),enc=x=>JSON.stringify(x,null,2)+"\n";
const exact={contract:"fbfe3408a7b11a7938d6588b29f3beb92d0d99aa",tests:"e84d1144f7bfc9991bacf80cf198ddca8b52a91e",driver:"b854b5293c963941dddb82d1498ff043033f33a8",renderer:"7c4709fa6cadda89eb0432cb1efeba1cf88cb4c1",query_plan:"4fff114aff69d0581ab438c7b283271048f7fa3e",binding:"83f46e5b8ed33d1b004f7969ea728c57fd16d044",official_format:"3b9e1dddb7e6439351b31b735a0b47979cbe2519"};
for(const [k,id]of Object.entries(exact))need(typeof R[k]==="string"&&pin(R[k]).git_blob===id,"EXACT_BEFORE:"+k);
need(R.official_format.includes("register_builtin_option format.width : Nat")&&R.official_format.includes("pretty f (format.width.get o)"),"LEAN419_REGISTERED_WIDTH_OPTION");
const pairs=[];function edit(raw,edits,label){let out=raw,spans=[];for(const [b,a]of edits){need(out.split(b).length===2,"UNIQUE:"+label);const offset_utf16=out.indexOf(b);out=out.replace(b,a);spans.push({offset_utf16,before:b,after:a});}let inverse=out;for(const s of [...spans].reverse()){need(inverse.slice(s.offset_utf16,s.offset_utf16+s.after.length)===s.after,"INVERSE_SPAN:"+label);inverse=inverse.slice(0,s.offset_utf16)+s.before+inverse.slice(s.offset_utf16+s.after.length);}need(inverse===raw,"WHOLE_INVERSE:"+label);pairs.push({label,before:pin(raw),after:pin(out),spans});return out;}
const contract=edit(R.contract,[["set_option pp.width 1000000","set_option format.width 1000000"]],"registered-option");
const anchor='        C.enable_reaping()\n        with tempfile.TemporaryDirectory(prefix="canonical-delta-owned-") as temporary:\n';
const addition='        for row in SELECTION["new_sources"]:\n            query=D.type_audit(row)\n            self.assertEqual(query.splitlines()[:4],[\n                ("import "+row["module"]).encode("utf-8"),b"set_option pp.all true",\n                b"set_option pp.universes true",b"set_option format.width 1000000"])\n            self.assertNotIn(b"set_option pp.width ",query)\n';
const tests=edit(R.tests,[[JSON.stringify(pin(R.contract)),JSON.stringify(pin(contract))],[anchor,addition+anchor]],"existing-case24-format-regression");
const driver=edit(R.driver,[[JSON.stringify(pin(R.contract)),JSON.stringify(pin(contract))],[JSON.stringify(pin(R.tests)),JSON.stringify(pin(tests))]],"driver-pin-closure");
const names={"public_common.py":R.common,"public_products.py":R.products,"public_native_call.py":R.native_call,"canonical_delta_contract.py":R.contract,"selection.json":R.selection,"test_canonical_delta.py":R.tests,"canonical_delta_verify.py":R.driver};
const binding=JSON.parse(R.binding),beforeFiles=new Function(R.renderer)()(H,names,binding,"files");
const actual=JSON.parse(R.CI_actual);
need(actual.after.commit==="36b14d098620b952949980ce72b9cb2f08e5c933"&&actual.after.tree==="e24a785f7923b55de7e16575fd0f878f4f73d7c1"&&actual.after.files===596,"EXACT_CURRENT_CI");
const predecessor={};
for(const [path,raw]of Object.entries(beforeFiles)){const p=pin(raw),v=actual.complete_after_files[path];need(v&&v.mode==="100644"&&v.type==="blob"&&v.sha===p.git_blob&&v.size===p.bytes,"ACTUAL_PREIMAGE:"+path);predecessor[path]={mode:"100644",type:"blob",git_blob:p.git_blob,bytes:p.bytes};}
const oldPred=R.renderer.match(/^const PREDECESSOR=.*;$/m)?.[0];need(oldPred,"PREDECESSOR_LITERAL");
const renderer=edit(R.renderer,[[JSON.stringify(pin(R.contract)),JSON.stringify(pin(contract))],[JSON.stringify(pin(R.tests)),JSON.stringify(pin(tests))],[JSON.stringify(pin(R.driver)),JSON.stringify(pin(driver))],[oldPred,"const PREDECESSOR="+JSON.stringify(predecessor)+";"],['need(rows.length===7&&new Set(rows.map(r=>r.path)).size===7,"SEVEN_EXPLICIT_CONTROL_REBINDINGS");','need(rows.length===5&&new Set(rows.map(r=>r.path)).size===5,"FIVE_EXPLICIT_CONTROL_REBINDINGS");']],"renderer-pin-and-exact-preimage-closure");
const plan=JSON.parse(R.query_plan),query_pairs=[];
for(const row of plan.records){const old=row.complete_utf8;need(old.split("set_option pp.width 1000000").length===2,"ONE_OPTION_PER_QUERY");const current=old.replace("set_option pp.width 1000000","set_option format.width 1000000");need(current.replace("set_option format.width 1000000","set_option pp.width 1000000")===old,"WHOLE_QUERY_INVERSE");query_pairs.push({module:row.module,before:pin(old),after:pin(current),offset_utf16:old.indexOf("pp.width"),before_token:"pp.width",after_token:"format.width"});row.complete_utf8=current;row.identity=pin(current);}
need(plan.records.length===33&&plan.explicit_names===266,"UNCHANGED_FULL_PUBLIC_QUERY_DOMAIN");
const afterNames={...names,"canonical_delta_contract.py":contract,"test_canonical_delta.py":tests,"canonical_delta_verify.py":driver};
const rendered=new Function(renderer)()(H,afterNames,binding,"render"),files=new Function(renderer)()(H,afterNames,binding,"files");
const map={schema:"p196.public-canonical-delta.format-width-file-map.v1",status:"SOURCE_ONLY_FIVE_CONTROL_MODIFICATIONS",current_CI:actual.after,
 before:Object.entries(beforeFiles).map(([path,raw])=>({path,identity:pin(raw)})),
 after:Object.entries(files).map(([path,raw])=>({path,identity:pin(raw)})),operations:rendered.operations,
 target:binding.target,unchanged_old7492_controls:true,native_execution:null};
return {schema:"p196.public-canonical-delta.lean419-format-width-construction.v1",status:"SOURCE_ONLY_NO_NEW_RUNTIME_RESULT",
 contract,tests,driver,renderer,query_plan:enc(plan),query_pairs,correspondence:{pairs,query_pairs,all_queries_unchanged_except_registered_option:true},
 rendered:enc(rendered),file_map:enc(map),files,selection:R.selection,binding:R.binding,
 native_source_changed:false,old7492_renderer_changed:false,current_24_cases:null,current_52_native:null,ref_updates:0};
};