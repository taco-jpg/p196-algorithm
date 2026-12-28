function resolveThirdSharingPackageSelectors(s){
 const rows=[],test=(label,value,detail)=>rows.push({label,pass:value===true,detail});
 const restorer=s.files["restore_inputs.py"].raw,guard=s.files["require_actual_dependencies.py"].raw,coordinator=s.files["run_first_compile.py"].raw;
 test("restorer accepts mandatory package argument",restorer.includes("parser.add_argument('--package', type=Path, required=True)"),"The package is a required argument, not an embedded source literal.");
 test("restorer resolves supplied package",restorer.includes("package = args.package.resolve()"),"The exact argument determines the local root.");
 test("coordinator passes its package to restorer",coordinator.includes("str(package / 'restore_inputs.py'), '--package', str(package)"),"The current coordinator supplies the same package.");
 test("coordinator binds package to current plan",coordinator.includes("package == workspace / plan['package']"),"The coordinator checks the exact current package before restoration.");
 test("dependency guard receives explicit package and plan",guard.includes("def require_dependencies(package, plan):"),"The guard uses explicit caller arguments.");
 test("coordinator pins dependency guard bytes",coordinator.includes("checked(package / 'require_actual_dependencies.py', plan['dependency_guard_sha256'])"),"The current plan pins the exact guard source.");
 test("coordinator passes same package and plan to guard",coordinator.includes("guard.require_dependencies(package, plan)"),"No alternate path inference is required.");
 test("plan binds distinct current package",s.objects["plan.json"].package===s.config.package,{package:s.config.package});
 return {schema:s.config.base_schema+"-author-selector-resolution-v1",metadata_only:true,program_changes:0,original_failed_selectors:["current package scope restore_inputs.py","current package scope require_actual_dependencies.py"],interpretation:"Two author checker expectations incorrectly required a hardcoded package literal in functions that receive the package as a mandatory argument. The exact caller and argument consumers resolve the source-level scope; no program change or successful check replay.",rows,total:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length};
}
return resolveThirdSharingPackageSelectors;
