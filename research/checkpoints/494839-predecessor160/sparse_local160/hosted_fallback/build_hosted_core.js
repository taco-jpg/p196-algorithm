function makeHostedCore(old,H){
  const root="/tmp/p196_sparse_unforced_third_494839";
  const inputNames={flat:"flat.json",leftRows:"left_rows.json",firstBase:"one_base.json",firstDelta:"one_delta.json",twoBase:"two_base.json",twoDelta:"two_delta.json",thirdBase:"third_base.json",lookup:"lookup.json"};
  const operations={};
  function change(name,text,before,after){
    if(before===after||text.split(before).length!==2)throw Error("nonunique source region "+name);
    (operations[name]??=[]).push({old:before,new:after});
    return text.replace(before,after);
  }
  let boundary=old.boundary.text;
  const b=JSON.parse(boundary);
  for(const input of b.inputs) boundary=change("boundary",boundary,JSON.stringify(input.path),JSON.stringify(root+"/inputs/"+inputNames[input.argument]));
  const boundaryPin=H.pin(boundary);
  let worker=old.worker.text;
  worker=change("worker",worker,"const SOURCE_ROOT='/workspace/scratch/494839441414/frontier_sparse_unforced_third';","const SOURCE_ROOT='"+root+"/source';");
  worker=change("worker",worker,"const OUT='/workspace/scratch/494839441414/root_sparse_unforced_third_execution';","const OUT='"+root+"/execution';");
  worker=change("worker",worker,worker.match(/^const BOUNDARY_PIN=.*;$/m)[0],"const BOUNDARY_PIN="+JSON.stringify(boundaryPin)+";");
  const workerPin=H.pin(worker);
  const priorBinding=JSON.parse(old.bindings.text),binding=JSON.parse(old.bindings.text);
  binding.worker_path=root+"/source/driver/run_sparse_once.cjs";
  binding.worker_pin=workerPin;
  binding.source_path=root+"/source/sparse_unforced_third_column.js";
  binding.boundary_path=root+"/source/BOUNDARY.json";
  binding.boundary_pin=boundaryPin;
  binding.output_root=root+"/execution";
  binding.node_path=root+"/runtime/node";
  binding.inputs=JSON.parse(boundary).inputs;
  const bindingText=JSON.stringify(binding,null,2)+"\n",bindingPin=H.pin(bindingText);
  operations.bindings=[{old:old.bindings.text,new:bindingText}];
  let monitor=old.monitor.text;
  monitor=change("monitor",monitor,"OUT=Path('/workspace/scratch/494839441414/root_sparse_unforced_third_execution')","OUT=Path('"+root+"/execution')");
  monitor=change("monitor",monitor,monitor.match(/^BINDINGS_PIN=.*$/m)[0],"BINDINGS_PIN="+JSON.stringify(bindingPin));
  const output={boundary:{text:boundary,pin:boundaryPin},worker:{text:worker,pin:workerPin},bindings:{text:bindingText,pin:bindingPin},monitor:{text:monitor,pin:H.pin(monitor)}};
  const changedFields=Object.keys(binding).filter(k=>JSON.stringify(binding[k])!==JSON.stringify(priorBinding[k]));
  const delta={schema:"P196.sparse-hosted-core-whole-source-inverse.v1",status:"SOURCE_ONLY_NOT_INVOKED",root,files:[],binding_changed_fields:changedFields,
    mathematical_program_unchanged:old.math.pin,algorithm_limits_unchanged:binding.algorithm_limits,process_limits_unchanged:binding.limits,
    qualification:"Only owned path and dependent identity bindings change. Every monitor function, worker function and mathematical source body remains exact."};
  for(const name of ["boundary","worker","bindings","monitor"]){
    let f=old[name].text;for(const op of operations[name]){if(f.split(op.old).length!==2)throw Error("forward region "+name);f=f.replace(op.old,op.new);}
    let r=output[name].text;for(const op of [...operations[name]].reverse()){if(r.split(op.new).length!==2)throw Error("inverse region "+name);r=r.replace(op.new,op.old);}
    if(f!==output[name].text||r!==old[name].text)throw Error("whole inversion "+name);
    delta.files.push({name,previous:old[name].pin,current:output[name].pin,operations:operations[name],whole_forward:true,whole_inverse:true});
  }
  return {root,output,delta};
}
