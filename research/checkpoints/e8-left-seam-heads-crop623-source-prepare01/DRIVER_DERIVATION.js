(function build(input) {
  function py(v, level=0) {
    if (v === null) return "None";
    if (typeof v === "boolean") return v ? "True" : "False";
    if (typeof v === "number" || typeof v === "string") return JSON.stringify(v);
    const pad="    ".repeat(level), next=pad+"    ";
    if (Array.isArray(v)) return v.length ? "[\n"+v.map(x=>next+py(x,level+1)).join(",\n")+"\n"+pad+"]":"[]";
    const rows=Object.entries(v);return rows.length?"{\n"+rows.map(([k,x])=>next+JSON.stringify(k)+": "+py(x,level+1)).join(",\n")+"\n"+pad+"}":"{}";
  }
  let t=input.baseline;const groups=[];
  function change(name,old_text,new_text,expected=null) {
    const count=t.split(old_text).length-1;
    if(!old_text||!count||(expected!==null&&count!==expected))throw Error(name+" count "+count);
    groups.push({name,old_text,new_text,count});
    t=t.split(old_text).join(new_text);
  }
  change("lane_slug","seven-fifteen-three","left-seam-heads");
  change("lane_snake","seven_fifteen_three","left_seam_heads");
  change("lane_status","SEVEN_FIFTEEN_THREE","LEFT_SEAM_HEADS");
  change("scope_diagnostic","three reviewed prefix modules and five endpoints","three reviewed LEFT, seam and heads modules and eleven endpoints");
  change("scope_diagnostic_fixed","three-source five-endpoint prefix scope","three-source eleven-endpoint LEFT, seam and heads scope");
  change("scope_descriptor_diagnostic","three-source five-endpoint prefix descriptor","three-source eleven-endpoint LEFT, seam and heads descriptor");
  function constant(name,value) {
    const m=[...t.matchAll(new RegExp("^"+name+" = ","gm"))];
    if(m.length!==1)throw Error("constant "+name);
    const start=m[0].index,rest=t.slice(start);
    const endMatch=/\n[A-Z][A-Z_0-9]* = /.exec(rest);
    if(!endMatch)throw Error("constant end "+name);
    const old=t.slice(start,start+endMatch.index);
    change("constant."+name,old,name+" = "+py(value)+"\n",1);
  }
  for (const [key,value] of Object.entries(input.constants))constant(key,value);
  const start=t.indexOf("def validate_primitive_plan("),end=t.indexOf("\ndef prepare(",start);
  if(start<0||end<0)throw Error("validator span");
  const old=t.slice(start,end);let v=old;
  function sub(a,b,count=1){const n=v.split(a).length-1;if(n!==count)throw Error("validator region "+a.slice(0,70)+" got "+n);v=v.split(a).join(b);}
  const a=v.indexOf("    source_apis, source_packets"),b=v.indexOf("    component =",a);
  sub(v.slice(a,b),input.source_loop);
  sub('STAGING["required_project_dependency_count"] == 101','STAGING["required_project_dependency_count"] == 100');
  sub('stage["accepted_crop_count"] == 1','stage["accepted_crop_count"] == 0 and\n         stage["preserved_accepted_crop_count"] == 1');
  sub('stage["endpoint_counts"] == [1, 2, 2]','stage["endpoint_counts"] == [5, 3, 3]');
  sub('all101_required_imports_must_equal_actual_restored_map','all100_required_imports_must_equal_actual_restored_map');
  sub('Current exact accepted101 and fixed same-cohort dependency graph differs','Current exact original100 and fixed same-cohort dependency graph differs');
  sub('specification["scope"]["endpoint_count"] == 5','specification["scope"]["endpoint_count"] == 11');
  sub('specification["scope"]["endpoint_counts"] == [1, 2, 2]','specification["scope"]["endpoint_counts"] == [5, 3, 3]');
  sub('specification["scope"]["union_dependency_count"] == 101','specification["scope"]["union_dependency_count"] == 100');
  sub('specification["scope"]["accepted_crop_count"] == 1','specification["scope"]["accepted_crop_count"] == 0 and\n         specification["scope"]["preserved_accepted_crop_count"] == 1');
  sub('api_types = [{"endpoint": original["namespace"] + "." + item[fields["name"]],','api_types = [{"endpoint": item[fields["name"]],');
  sub('for item in source_apis[name]["public_types"]]','for item in source_apis[name][original["api_public_types_field"]]]');
  sub('STAGING["complete101_binding"]','STAGING["complete100_binding"]');
  sub('"e8-left-seam-heads-crop623-complete-accepted101-v1"','"e8-left-seam-heads-crop623-complete-accepted100-v1"');
  sub('complete["count"] == len(complete["records"]) == 101','complete["count"] == len(complete["records"]) == 100');
  sub('complete["accepted_crop_count"] == 1','complete["accepted_crop_count"] == 0 and\n         complete["preserved_accepted_crop_count"] == 1');
  sub('set(complete["records"]) - set(original622) == {crop_module}','set(complete["records"]) <= set(original622) and crop_module not in complete["records"]');
  sub('all(name == crop_module or original622[name] == record','all(original622[name] == record');
  sub('Exact accepted101 required records in preserved admitted Crop623 differ','Exact original100 required records in preserved admitted Crop623 differ');
  sub('set(complete["records"]) == seen and len(seen) == 101','set(complete["records"]) == seen and len(seen) == 100');
  sub('Exact accepted101 union and fixed prefix predecessor graph differ','Exact original100 union and fixed LEFT, seam and heads predecessor graph differ');
  change("validate_primitive_plan.exact_source_review_adapters_and_100_records",old,v,1);
  const functionEdits={
    validate_static:[['len(manifest["bundle_files"]) == 42','len(manifest["bundle_files"]) == '+input.bundle_count]],
    prepare:[
      ['len({name for name, _ in prepared}) == 45','len({name for name, _ in prepared}) == '+input.data_writes],
      ['STAGING["fresh_write_count"] == 52','STAGING["fresh_write_count"] == '+input.all_writes],
      ['"selected_endpoint_count": 5','"selected_endpoint_count": 11'],
      ['"printed_endpoints": 5','"printed_endpoints": 11'],
      ['"required_project_dependencies": 101','"required_project_dependencies": 100']],
    checked_staging:[['record["selected_endpoint_count"] == 5','record["selected_endpoint_count"] == 11'],['record["accepted_dependency_count"] == 101','record["accepted_dependency_count"] == 100']],
    freeze:[['"printed_endpoints": 5','"printed_endpoints": 11'],['"required_project_dependencies": 101','"required_project_dependencies": 100']]
  };
  for (const [name,pairs] of Object.entries(functionEdits)){
    const start=t.indexOf("def "+name+"("),rest=t.slice(start),m=/\n(?:def |if __name__)/.exec(rest);
    const end=m?start+m.index:t.length;const old=t.slice(start,end);let v=old;
    for (const [a,b] of pairs){if(v.split(a).length!==2)throw Error("function "+name+" "+a);v=v.replace(a,b);}
    change("function."+name,old,v,1);
  }
  let back=t;for(const g of [...groups].reverse()){if(back.split(g.new_text).length-1!==g.count)throw Error("reversecount "+g.name);back=back.split(g.new_text).join(g.old_text);}
  if(back!==input.baseline)throw Error("inverse");
  return {text:t,groups};
})