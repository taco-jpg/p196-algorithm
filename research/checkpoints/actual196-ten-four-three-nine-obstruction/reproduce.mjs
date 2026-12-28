export function reproduce(files) {
  const expected={"AUTHOR_INPUTS.json":{"bytes":178886,"sha256":"750fdf140a8646e76294ba4ab8dca8810473fb5b0eb6d087bdd1f57945bad0e3","git_blob":"13e6976a3598349734f6209f9fe270174d5ead86"},"check_source.js":{"bytes":9479,"sha256":"bf8f9e8c6efa638e89d0502214d4dde1f7231181bd7a5c462368f60e3feba3fe","git_blob":"3687895efe3f40695d665d6005204f3c4a80c612"},"hash_runtime.js":{"bytes":7630,"sha256":"330683e993e73a983546604df9750664650c36c937d2c8f1ef2456af32d36ffd","git_blob":"054d3a51b3522e239823caa5a9da42ab8c835ad3"},"API_BINDINGS.json":{"bytes":7562,"sha256":"cb480b6ca8ec16bddad4e5b95a8abd1fd10f57f83c363d4065285a9ab2ea40e9","git_blob":"a4deec94b9bbcc43f73135755d5e83bc600dc563"}};
  const hm={exports:{}};new Function("module",files["hash_runtime.js"])(hm);const H=hm.exports.H;
  const pins=Object.entries(expected).map(([name,pin])=>({name:"returned artifact "+name,pass:JSON.stringify(H(files[name]))===JSON.stringify(pin)}));
  if(pins.some(x=>!x.pass))throw new Error("Returned artifact pin mismatch");
  const input=JSON.parse(files["AUTHOR_INPUTS.json"]),api=JSON.parse(files["API_BINDINGS.json"]);
  const apiMatch={name:"returned complete API binding",pass:JSON.stringify(input.api)===JSON.stringify(api)};
  const m={exports:{}};new Function("module",files["check_source.js"])(m);
  const current=m.exports.run(input,H),checks=[...current.checks,...pins,apiMatch];
  return {status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,current_source_checks:current.passed,returned_artifact_checks:pins.length+1,lean_invocations:0,prior_suite_replays:0,checks};
}
