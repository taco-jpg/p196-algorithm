"""Optional pure-DATA reproduction; no proof compiler, checker or provider calls."""
import importlib.util,json,pathlib,shutil,sys
review=pathlib.Path(sys.argv[1]).resolve()
out=pathlib.Path(sys.argv[2]).resolve()
out.mkdir(parents=True,exist_ok=False)
for key,carrier in [('column24',review/'candidate/parent'),('forward26',review/'candidate'),('parent',review/'candidate/parent/parent')]:
    d=out/key;d.mkdir()
    (d/'packet').symlink_to(carrier,target_is_directory=True)
    if key!='parent':
        (d/'readback').mkdir()
        shutil.copyfile(review/key/'AUTHOR_PUBLICATION_READBACK.json',d/'readback/SOURCE_READBACK.json')
        shutil.copyfile(review/key/'AUTHENTICATED_GIT_INPUT.json',d/'AUTHENTICATED_GIT_INPUT.json')
spec=importlib.util.spec_from_file_location('source_review',review/'INDEPENDENT_SOURCE_DATA_CHECKER.py')
module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
module.BASE=out
module.ROOTS={k:out/k/'packet' for k in ['column24','forward26','parent']}
print(json.dumps([module.review(k) for k in ['column24','forward26']]))
