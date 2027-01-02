#!/usr/bin/env python3
"""Pinned helper projections; no historical test-module entrypoint is executed."""
from pathlib import Path
import ast
import copy
import hashlib
import json
import re
import resource
import sys
from types import SimpleNamespace

SPECS = [
  {
    "package": "public-p196-euler-orders-continuation",
    "test": "test_euler_orders.py",
    "test_pin": {
      "bytes": 52931,
      "sha256": "120ae7f8d35276292d111d9db860a61560acf826f35834cf0d63504cdd63f832",
      "git_blob": "3a952cdadc9118dcbf52d12a82ff628eb8c9afba"
    },
    "function": "observed_source",
    "function_pin": {
      "bytes": 337,
      "sha256": "f1e1a2cdbe49095efc469c682bf4141f783c0c125c5f87275beefdb6835d4450",
      "git_blob": "de09d15a9741c492f3aaf884d6a18fd813372682"
    },
    "native": "euler_orders_native.py",
    "native_pin": {
      "bytes": 28143,
      "sha256": "882f092955fb401bc039d239cc4652fa6939265d21293dacf573e99ff45439fd",
      "git_blob": "05be9974c1e6f2140f9cd37a815accd9dbf883a2"
    },
    "core": "euler_orders_core.py",
    "core_pin": {
      "bytes": 25586,
      "sha256": "b223fe84653b2ca6b51835e7330b9e1daa028fc0da2cc379b6c521021217a039",
      "git_blob": "f821242e4af98b72049e8bb0ee1341ef798c796a"
    },
    "bootstrap": "euler_orders_bootstrap.py",
    "bootstrap_pin": {
      "bytes": 3324,
      "sha256": "44aaf26342b1d3beceaf41c074205c7eea527a0a02c1dd07d9871f8b5eeaa703",
      "git_blob": "f7ec5b00407d11e503e2f5cf708e7c07841b3dce"
    },
    "manifest_pin": {
      "bytes": 1928,
      "sha256": "2755b24a14276125c5a0f7335b78a76eddd58fe1353885e2a19d85a8b91f7383",
      "git_blob": "169d13db3a80466f8dd1be94bc5e05ed5b70a820"
    }
  },
  {
    "package": "public-p196-completed-common05",
    "test": "test_common05.py",
    "test_pin": {
      "bytes": 53076,
      "sha256": "484615a4ea9389431e1735f24266607d030c43fbd8e6bd119d10c89f94408737",
      "git_blob": "ff763f75f3d2e62650df87bbfe2873c140322633"
    },
    "function": "observed_source",
    "function_pin": {
      "bytes": 337,
      "sha256": "fca3e9f54105361a32d124a1d06aedc7bc37f3f03d5eb1fac82ba4ad8df4c0c5",
      "git_blob": "430cf1ad244b541f0ec9e19400aa2f17ea0c9d13"
    },
    "native": "common05_native.py",
    "native_pin": {
      "bytes": 28203,
      "sha256": "4be59e6349a080c95230f7c939c45b4bf184858aa16a98ee824fbd865d776e32",
      "git_blob": "b2e37bd0a41d52e438a789acbde1f9ea9980421f"
    },
    "core": "common05_core.py",
    "core_pin": {
      "bytes": 36166,
      "sha256": "b069f087874fed24aa954d20d1e0bc499098c214339a9f986db95ac094dc9c1e",
      "git_blob": "acdf207c6c23aed4d482204a3058c8534b41489d"
    },
    "bootstrap": "common05_bootstrap.py",
    "bootstrap_pin": {
      "bytes": 3323,
      "sha256": "45a51e8140160aa37349b138c10e779b67e52c60837c70a6854ca75f9e7d3f43",
      "git_blob": "7f62b786ba5b6785d858884d1c15b1ef4febee42"
    },
    "manifest_pin": {
      "bytes": 1903,
      "sha256": "3790f976cd6ebbb94ee8d4d1eed2f1844a85ef5a0488b9a68b81ee2a7d67c1c4",
      "git_blob": "a29b92d70caa8e28072fc18206fdf85526d006e0"
    }
  },
  {
    "package": "public-p196-nexttrim-continuation",
    "test": "test_nexttrim.py",
    "test_pin": {
      "bytes": 51352,
      "sha256": "d0bc0b138a1a7e1de535b294e6407b52dc71069647770902c724d6fad59f30c9",
      "git_blob": "8aed256cb6ea56ea8c5172222e6b06f2719e196e"
    },
    "function": "observed_source",
    "function_pin": {
      "bytes": 337,
      "sha256": "c17943157d733c19077f2b153aefcbed02d3a409a15116072de0a1ffe256c099",
      "git_blob": "8ae11d164a82070dfbb3cf07406fdc310e074bab"
    },
    "native": "nexttrim_native.py",
    "native_pin": {
      "bytes": 29080,
      "sha256": "2f0c77bd2ec68f3cfd322242bd9406d4f04b512455e69b6b8a3bd1eb4a86a913",
      "git_blob": "1d35487e2a3ebedfedf7d2f6e4089079db44a058"
    },
    "core": "nexttrim_core.py",
    "core_pin": {
      "bytes": 35420,
      "sha256": "d2fdeada9cb9948bc4b9c7895bc95eb0a18837c1dd6f2ca9b79587a4828ad1e6",
      "git_blob": "17f9ad63cd0df6358f4eb017da85eec08ca46932"
    },
    "bootstrap": "nexttrim_bootstrap.py",
    "bootstrap_pin": {
      "bytes": 3340,
      "sha256": "9b99d7c0dc2591a730d49f17466f85054bd720c6e73ee7194c973e85fc668e58",
      "git_blob": "16769b6569494c31ec59c5a0c0cc53525fee136c"
    },
    "manifest_pin": {
      "bytes": 1903,
      "sha256": "8a19cd7bab42c3528b7e31cee0f2b7dcf74f06bad44187076f0199c3967ecf62",
      "git_blob": "133950c35f6e6629579d6bce186d0f046433201e"
    }
  },
  {
    "package": "public-p196-completed-common04",
    "test": "test_common04.py",
    "test_pin": {
      "bytes": 52464,
      "sha256": "c9db78341347eb19c3796becd0d48c52e91117059d57b6228eec6544171ecb7a",
      "git_blob": "a883f98fb4ddff7d4d0ff8d773684d2b26ae8608"
    },
    "function": "observed_source",
    "function_pin": {
      "bytes": 337,
      "sha256": "a1a48a406f1e46e9a0c3712210334e2d2b85c09a9ec623d723a69d18ea6878a4",
      "git_blob": "f4c78c97354279167ff9fb32cc4d7177233baee8"
    },
    "native": "common04_native.py",
    "native_pin": {
      "bytes": 28199,
      "sha256": "f918b520be8cec73c07a61b72eaaa5123140455b224f88a045eda8072c1d8ed7",
      "git_blob": "ea1915d5b219e36575275d0c5a8be4668d512e80"
    },
    "core": "common04_core.py",
    "core_pin": {
      "bytes": 35877,
      "sha256": "46bb0423ec814172fdbb01477739cf4ce0e41bdd6a6820551f671b72f3a8aced",
      "git_blob": "1bf80cfd984cf2dc8218f2c882381fb839de4cbc"
    },
    "bootstrap": "common04_bootstrap.py",
    "bootstrap_pin": {
      "bytes": 3330,
      "sha256": "7a505d27b2431f010e1ad41ea09abd71e116d92aefa9e04bcc30fbf5ad81f6e5",
      "git_blob": "36f87d048625682f42ac332f377033cb5acf69d1"
    },
    "manifest_pin": {
      "bytes": 1904,
      "sha256": "2d2eb4fd3c822ac98b522cef8836b1036da2f5c5ff59475ba243e475e749e9e3",
      "git_blob": "025444c24cda264f17f84f6924a864dabfcdac14"
    }
  },
  {
    "package": "public-p196-completed-prefix",
    "test": "test_completed.py",
    "test_pin": {
      "bytes": 51984,
      "sha256": "e66ff09a74ed97bf204721f8999f57afcd0655745b1fc654121dc28dec24a6d7",
      "git_blob": "467269b9d87c05b8cb345352cfce7910f26189fb"
    },
    "function": "observed_source",
    "function_pin": {
      "bytes": 336,
      "sha256": "537e171d663dedae6add73c1340cb1b8919f87ac79a9ee79e7101303a16011cc",
      "git_blob": "a2e9b1c88ef54a069fa8f78072c30f7e62155606"
    },
    "native": "completed_native.py",
    "native_pin": {
      "bytes": 28203,
      "sha256": "5e8948de01d7811f1316dc67f3e0d7e5f2ffa6e853ef1e46da93cea0328542cf",
      "git_blob": "a14c9c20e0992e61db11abb875708c7a701953b4"
    },
    "core": "completed_core.py",
    "core_pin": {
      "bytes": 35521,
      "sha256": "33ea05275c287f6ee38408be2322ca0b892048360e596809dfbf62ac6ac1ada8",
      "git_blob": "922b34c7172d2199e49e4d24b2924de6944e637f"
    },
    "bootstrap": "completed_bootstrap.py",
    "bootstrap_pin": {
      "bytes": 3465,
      "sha256": "cbb9d3effb2a6bc390f5ab8e9286fbd8b07d66bb5df3be471ae7367c13df920e",
      "git_blob": "c74147097f82d0fb591730b35a4619119d9af40c"
    },
    "manifest_pin": {
      "bytes": 1910,
      "sha256": "133d12d3fb7248605a4627b5576bdef48de856ed836b84aa73e7da692c7b5c54",
      "git_blob": "9b69bfe644b73bd230e8b9e6c8bb42667dd4ed3c"
    }
  },
  {
    "package": "public-p196-continued",
    "test": "test_domain.py",
    "test_pin": {
      "bytes": 20320,
      "sha256": "dd0f01ee641fc505d3b70e5d82f000d405b221fba0e3f82a48fed4aff00d1ed7",
      "git_blob": "98bdaec856234fedf5d879c34ed7dac333b062ff"
    },
    "function": "current_source",
    "function_pin": {
      "bytes": 1190,
      "sha256": "7c0d6a1ee81659f467f63f7bd068b7a9d63e80c81f9711423e29e4f434b1ea06",
      "git_blob": "2baefcda9493af6b40d9287989889a10c3ece9d5"
    },
    "native": "resume_native.py",
    "native_pin": {
      "bytes": 32032,
      "sha256": "7173ec4b77482b2466c5bbdea4768a5c76f2177f68e0a8dc83ec4ba89ee80efe",
      "git_blob": "0a5b317017ae669e1e6ac0950b551c7eaf1d969a"
    },
    "core": "resume_core.py",
    "core_pin": {
      "bytes": 40541,
      "sha256": "9b71e225c93be6b470beaf5c6e970bb0dd934b7dbb914882eee5047df6cbcedf",
      "git_blob": "33ff5117b5f48fc2f6af6754ab99d8f54adeb668"
    },
    "bootstrap": "resume_bootstrap.py",
    "bootstrap_pin": {
      "bytes": 3577,
      "sha256": "9937980462ef5c29c5deb597ad079db54e4872ebc02fe04db6a1ad6e3095007e",
      "git_blob": "d3d469226b8fda4256be75884ec7f40fcb601fef"
    },
    "manifest_pin": {
      "bytes": 3334,
      "sha256": "889e0375cfb3d02ab18184d399c6789df55dcbc9ceb899f713f1f8713289b271",
      "git_blob": "71bbfcf7761629c6309c33d30a3b2342dd093267"
    }
  }
]
EXPECTED_16 = ("test_01_complete_source_prefix_and_frozen_owner_domain","test_02_whole_source_pair_inverse_and_undeclared_drift_refusals","test_03_exact_two_new_archive_root_and_twenty_closed_scopes","test_04_complete_original_run_prefix_and_artifact_metadata","test_05_closed_archive_and_four_metadata_route_refusals","test_06_real_transport_direct_signed_and_failure_preservation","test_07_exact_two_archive_finish_and_once_only_counts","test_08_real_zip_layout_crc_and_member_refusals","test_09_complete_original_diagnostic_and_exact_two_archive_provenance","test_10_whole_diagnostic_scope_cases_and_census_refuse_relabeling","test_11_literal_native7_restore_scope_and_failure_nonpromotion","test_12_new_bridge_retains_original_failure_and_zero_replay_credit","test_13_literal_suffix_roundtrip_and_complete_current_refusals","test_14_exact_same_run_delivery_and_qualified_custody","test_15_complete_retained_transport_and_inventory_bytes","test_16_same_source_runtime_limits_and_input_pin_guards")
MODULE = "P196.Boundaries.Seams.MovingAntiCopyTransfer"

def need(ok,label):
    if not ok:raise ValueError(label)

def identity(raw):
    need(type(raw) is bytes,"Whole bytes before helper parsing")
    digest=hashlib.sha1()
    digest.update(b"blob "+str(len(raw)).encode()+b"\0")
    digest.update(raw)
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":digest.hexdigest()}

def check_pin(pin):
    need(type(pin) is dict and set(pin)=={"bytes","sha256","git_blob"}
         and type(pin["bytes"]) is int and 0<=pin["bytes"]<=1048576
         and type(pin["sha256"]) is str and re.fullmatch("[0-9a-f]{64}",pin["sha256"])
         and type(pin["git_blob"]) is str and re.fullmatch("[0-9a-f]{40}",pin["git_blob"]),
         "Exact bounded helper identity")

def read_checked(path,pin):
    check_pin(pin);path=Path(path)
    need(not path.is_symlink() and path.is_file() and path.stat().st_size==pin["bytes"],
         "Exact ordinary helper source")
    raw=path.read_bytes()
    need(identity(raw)==pin,"Whole helper source before parsing")
    return raw

def method_tuple(tree,expected):
    values=[n.value for n in tree.body if isinstance(n,ast.Assign)
            and any(isinstance(t,ast.Name) and t.id=="EXPECTED_METHODS" for t in n.targets)]
    need(len(values)==1 and isinstance(values[0],ast.Tuple),"One literal prior method tuple")
    need(all(isinstance(x,ast.Constant) and type(x.value) is str for x in values[0].elts),
         "Only literal prior method names")
    actual=tuple(x.value for x in values[0].elts)
    need(actual==expected and len(actual)==len(set(actual))==16,
         "Exact retained sixteen-method domain")
    return actual

def project(raw,expected,filename,name,function_pin,bindings,expected_methods=None):
    check_pin(expected);check_pin(function_pin)
    need(type(raw) is bytes and len(raw)<=1048576 and identity(raw)==expected,
         "Authenticate whole source before AST or execution")
    need(type(name) is str and name in ("observed_source","current_source","selected"),
         "Finite plain helper name")
    text=raw.decode("utf-8","strict");tree=ast.parse(text,filename=filename,mode="exec")
    nodes=[n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef)) and n.name==name]
    need(len(nodes)==1 and isinstance(nodes[0],ast.FunctionDef),"One synchronous helper definition")
    node=nodes[0];args=node.args
    need(not node.decorator_list and node.returns is None and node.type_comment is None
         and not getattr(node,"type_params",[]) and not args.posonlyargs and not args.kwonlyargs
         and args.vararg is None and args.kwarg is None and not args.defaults and not args.kw_defaults
         and [x.arg for x in args.args]==["cfg","held"] and all(x.annotation is None for x in args.args),
         "Plain exact two-argument helper without definition-time execution")
    need(not any(isinstance(x,(ast.Import,ast.ImportFrom,ast.Global,ast.Nonlocal,ast.Lambda,
                               ast.ClassDef,ast.AsyncFunctionDef))
                 or isinstance(x,ast.FunctionDef) and x is not node for x in ast.walk(node)),
         "No nested import or definition in a projected helper")
    segment=ast.get_source_segment(text,node)
    need(type(segment) is str and identity(segment.encode("utf-8"))==function_pin,
         "Complete literal helper function identity")
    need(type(bindings) is dict and not ({"__builtins__",name}&set(bindings)),
         "Only explicit inert helper bindings")
    namespace={"__builtins__":{"dict":dict,"sorted":sorted},**bindings}
    code=compile(ast.Module(body=[node],type_ignores=[]),filename,"exec",dont_inherit=True)
    exec(code,namespace)
    need(set(namespace)=={"__builtins__",*bindings,name},"Only the selected function is defined")
    result=SimpleNamespace(**{name:namespace[name]})
    if expected_methods is not None:result.EXPECTED_METHODS=method_tuple(tree,expected_methods)
    return result

def memory():
    return {"peak_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
            "address_space_bytes":list(resource.getrlimit(resource.RLIMIT_AS)),
            "cpu_seconds":list(resource.getrlimit(resource.RLIMIT_CPU))}

def validate_report(row):
    keys={"schema","status","sources","projected_functions","antecedent_methods","whole_sources_rechecked",
          "historical_test_entrypoints_executed","new_imports","rebound_imports",
          "memory_before","memory_after","original_endpoint_requests","native_execution","Root_authority"}
    need(type(row) is dict and set(row)==keys
         and row["schema"]=="p196.public-native.literal-case-helpers.v1"
         and row["status"]=="PINNED_LITERAL_HELPERS_ONLY","Exact helper observation")
    want=[{"package":s["package"],"test":s["test"],"whole":s["test_pin"],
           "function":s["function"],"function_identity":s["function_pin"],
           "native":s["native_pin"],"core":s["core_pin"],"bootstrap":s["bootstrap_pin"]}
          for s in SPECS]
    need(row["sources"]==want and type(row["projected_functions"]) is int and row["projected_functions"]==6
         and row["antecedent_methods"]==list(EXPECTED_16) and row["whole_sources_rechecked"] is True
         and type(row["historical_test_entrypoints_executed"]) is int
         and row["historical_test_entrypoints_executed"]==0
         and row["new_imports"]==row["rebound_imports"]==[],
         "Six exact projections without historical module imports")
    for sample in (row["memory_before"],row["memory_after"]):
        need(type(sample) is dict and set(sample)=={"peak_rss_kib","address_space_bytes","cpu_seconds"}
             and type(sample["peak_rss_kib"]) is int and sample["peak_rss_kib"]>=0,
             "Measured process peak memory")
        for key in ("address_space_bytes","cpu_seconds"):
            need(type(sample[key]) is list and len(sample[key])==2
                 and all(type(x) is int for x in sample[key]),"Measured unchanged resource pair")
    need(row["memory_after"]["peak_rss_kib"]>=row["memory_before"]["peak_rss_kib"]
         and row["memory_before"]["address_space_bytes"]==row["memory_after"]["address_space_bytes"]
         and row["memory_before"]["cpu_seconds"]==row["memory_after"]["cpu_seconds"]
         and 0<row["memory_after"]["address_space_bytes"][0]<=8589934592,
         "Same existing address-space cap; no resource override")
    need(type(row["original_endpoint_requests"]) is int and row["original_endpoint_requests"]==0
         and row["native_execution"] is False and row["Root_authority"] is None,
         "Helper observations grant no acquisition or native authority")
    return row

def helpers(current_bootstrap):
    before_modules={k:id(v) for k,v in sys.modules.items()};before_memory=memory()
    parents=[];layers=[];parent=current_bootstrap
    for spec in SPECS:
        need(parent.MANIFEST_PIN==spec["manifest_pin"],"Exact previous control-manifest link")
        manifest=parent.previous_manifest()
        need(manifest==parent.PREVIOUS_MANIFEST,"Literal already-loaded previous manifest")
        package=parent.PREVIOUS;native=parent.N
        need(package.name==spec["package"] and not package.is_symlink()
             and Path(native.__file__).resolve()==(package/spec["native"]).resolve()
             and Path(native.R.__file__).resolve()==(package/spec["core"]).resolve()
             and Path(native.B.__file__).resolve()==(package/spec["bootstrap"]).resolve()
             and native.B.PACKAGE.resolve()==package.resolve(),
             "Reuse only exact already-loaded production modules")
        for name,pin in ((spec["test"],spec["test_pin"]),(spec["native"],spec["native_pin"]),
                         (spec["core"],spec["core_pin"]),(spec["bootstrap"],spec["bootstrap_pin"])):
            need(manifest["files"].get(name)==pin,"Exact selected predecessor role")
            read_checked(package/name,pin)
        parents.append((parent,manifest));layers.append((spec,package,native));parent=native.B
    need(parent.unchanged_old_controls() is True,"Literal original shared controls")
    previous=None
    for spec,package,native in reversed(layers):
        raw=read_checked(package/spec["test"],spec["test_pin"])
        bindings={"copy":copy,"hashlib":hashlib,"json":json,"R":native.R,"S":native.S,
                  "MODULE":MODULE,"OldCases":previous}
        previous=project(raw,spec["test_pin"],str(package/spec["test"]),spec["function"],
                         spec["function_pin"],bindings,EXPECTED_16 if spec is SPECS[0] else None)
    for old,manifest in parents:need(old.previous_manifest()==manifest,"Whole previous source recheck")
    after_modules={k:id(v) for k,v in sys.modules.items()}
    new_imports=sorted(set(after_modules)-set(before_modules))
    rebound=sorted(k for k in before_modules if after_modules.get(k)!=before_modules[k])
    need(not new_imports and not rebound,"Projection imports or rebinds no modules")
    report={"schema":"p196.public-native.literal-case-helpers.v1","status":"PINNED_LITERAL_HELPERS_ONLY",
      "sources":[{"package":s["package"],"test":s["test"],"whole":s["test_pin"],
                  "function":s["function"],"function_identity":s["function_pin"],
                  "native":s["native_pin"],"core":s["core_pin"],"bootstrap":s["bootstrap_pin"]} for s in SPECS],
      "projected_functions":6,"antecedent_methods":list(EXPECTED_16),"whole_sources_rechecked":True,
      "historical_test_entrypoints_executed":0,"new_imports":new_imports,"rebound_imports":rebound,
      "memory_before":before_memory,"memory_after":memory(),
      "original_endpoint_requests":0,"native_execution":False,"Root_authority":None}
    previous.PROJECTION_REPORT=validate_report(report)
    return previous
