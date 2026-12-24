#!/usr/bin/env python3
"""Generate fixed mappings and audited operational adapters; never propagate/search."""
import hashlib,json
from pathlib import Path

ROOT=Path(__file__).resolve().parent
SPATIAL=ROOT.parent.parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
pins={
 SPATIAL/'joined_left13/join_engine.cpp':'7b1245d1909497b85eb3181cd97c7db92ab6e310053d63746095bc27aa8e7c65',
 SPATIAL/'charged_left13/engine_api.js':'8351bb5eb98618f17a3a3065b14f0a5b29083796087295d0a47445764ede62c4',
 SPATIAL/'charged_left13/restore.js':'e7dc688000cc41f7ca7026360bcda167308cd3e33ae191905f17c4846756dcfd',
 SPATIAL/'even_row_diagnostic/mapping.json':'df57ae6eafa5f70196301d7796b540fe04df07d1522c617027170a99bcde4b66',
 ROOT.parent/'even_path.hpp':'8d8568a72689d50cc41789fa0e6e910aade7a044cc887433839e6ad92fc8cd63',
 ROOT.parent/'lean_foundation/manifest.json':'e6604f38ef83dc80bdf2428134886dd5445285ef3b079f51e26aa1d8d97ca2c0',
 SPATIAL/'headed_left13/head_model.js':'742b2b548b202450707b0f8f810487f8e2792e3c94e9bbe4bd20ea47b7f74331',
}
for p,h in pins.items():assert sha(p)==h,str(p)
mapping=read(SPATIAL/'even_row_diagnostic/mapping.json')
assert len(mapping['strips'])==114
fmt=lambda xs:'{'+','.join(str(x) for x in xs)+'}'
header=['#pragma once','#include <cstdint>','namespace p196_path_mapping {',
        'struct Row {std::uint32_t phase,cells[17][9],constraints[17][3],left[3],right[5],highLeft[2],lowHead[2],boundaries[3];};',
        'inline constexpr Row rows[114]={']
for ri,row in enumerate(mapping['strips']):
    assert row['phase']==2*ri and len(row['rows'])==17
    assert all(len(c['variables'])==9 and len(c['original_constraints'])==3 for c in row['rows'])
    cells='{'+','.join(fmt(c['variables']) for c in row['rows'])+'}'
    constraints='{'+','.join(fmt(c['original_constraints']) for c in row['rows'])+'}'
    boundaries=[row['left_pad_constraint'],row['right_pad_constraint'],row['terminal_sum_constraint']]
    assert all(0<=i<12312 for i in boundaries)
    header.append('{'+','.join([str(row['phase']),cells,constraints,fmt(row['left_variables']),
        fmt(row['right_variables']),fmt(row['high_left']),fmt(row['low_head']),fmt(boundaries)])+'},')
header+=['};','} // namespace p196_path_mapping','']
(ROOT/'path_mapping.hpp').write_text('\n'.join(header))

cpp=(SPATIAL/'joined_left13/join_engine.cpp').read_text()
cpp=cpp.replace('// No physical equations, filters, symmetry cuts, or variable-order changes.',
                '// Existing ordinary tables plus the separately verified complete-row filter; original DFS policy retained.')
anchor='#include <vector>\n'
assert cpp.count(anchor)==1
cpp=cpp.replace(anchor,anchor+'#include <utility>\n#include "../even_path.hpp"\n#include "path_mapping.hpp"\n')
anchor='require(r.f.peek()==EOF,"Trailing binary bytes");cache.reserve(32768);'
assert cpp.count(anchor)==1
cpp=cpp.replace(anchor,anchor+'initializePaths();')
start=cpp.index('    bool propagate(const std::vector<U32> &initial) {')
end=cpp.index('    void undo(',start)
cpp=cpp[:start]+'#include "path_methods.inc"\n\n'+cpp[end:]
start=cpp.index('int main(int argc,char **argv)')
cpp=cpp[:start]+r'''int main(int argc,char **argv){try{
    require(argc==5 || argc==6,"Usage: engine INPUT.bin OUTPUT.dynamic.json MAX_DECISIONS MILLISECONDS [propagate_all|propagate_undo]");
    Engine e(argv[1]);const U64 before=e.stats[2];U64 spent=0;bool okay=true;
    if(argc==6){
        const std::string mode=argv[5];require(mode=="propagate_all" || mode=="propagate_undo","Unknown no-search control mode");
        require(std::stoull(argv[3])==0,"Propagation controls cannot request DFS attempts");
        const U64 mark=e.trail.size();std::vector<U32> initial;
        for(U32 ci=0;ci<e.nc;++ci)initial.push_back(ci);
        okay=e.propagate(initial);if(mode=="propagate_undo")e.undo(mark);
    }else spent=e.advance(std::stoull(argv[4]),std::stoull(argv[3]));
    e.write(argv[2]);
    std::cout<<"{\"decision_delta\":"<<e.stats[2]-before<<",\"decisions\":"<<e.stats[2]<<",\"milliseconds\":"<<spent<<",\"status\":";
    quote(std::cout,e.status==0?"UNKNOWN":e.status==1?"CANDIDATE":"EXHAUSTED_COMPUTATIONAL_ONLY");
    std::cout<<",\"propagation_ok\":"<<(okay?"true":"false")<<",\"no_search_control\":"<<(argc==6?"true":"false")<<"}\n";
    return 0;
}catch(const std::exception &e){std::cerr<<e.what()<<'\n';return 1;}}
'''
(ROOT/'path_engine.cpp').write_text(cpp)

api=(SPATIAL/'charged_left13/engine_api.js').read_text()
start=api.index(' function propagate(c,initial,cache){')
end=api.index(' function undo(c,mark)',start)
api=api[:start]+' function propagate(c,initial,cache){return pathRuntime.propagate(c,initial,cache);}\n'+api[end:]
prologue="'use strict';\nconst fs=require('fs'),path=require('path'),crypto=require('crypto'),assert=require('assert/strict');\n"
prologue+="const sha=p=>crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex');\n"
for name in ['path_runtime.js','path_filter.js']:
    prologue+="assert.equal(sha(path.join(__dirname,'"+name+"')),'"+sha(ROOT/name)+"');\n"
prologue+="const pathRuntime=require('./path_runtime.js');\n"
hm=read(SPATIAL/'headed_left13/model_manifest.json')
epilogue="\nconst base=module.exports;\nfunction build(){\n"
epilogue+=" const file=path.join(__dirname,'../../headed_left13/templates/fresh.json');\n"
epilogue+=" assert.equal(sha(file),'"+hm['fresh_sha256']+"');const c=base.decodeState(fs.readFileSync(file,'utf8'));\n"
metadata={'kind':'redundant_exact_even_row_path','mapping_sha256':pins[SPATIAL/'even_row_diagnostic/mapping.json'],
 'Lean_foundation_manifest_sha256':pins[ROOT.parent/'lean_foundation/manifest.json'],
 'pure_native_filter_sha256':pins[ROOT.parent/'even_path.hpp'],
 'reference_filter_sha256':sha(ROOT/'path_filter.js'),'reference_scheduler_sha256':sha(ROOT/'path_runtime.js'),
 'native_scheduler_sha256':sha(ROOT/'path_methods.inc'),'mapping_header_sha256':sha(ROOT/'path_mapping.hpp'),
 'row_count':114,'row_width':17,'state_count':40,'cell_columns':9,'ordinary_constraints_retained':14279,
 'ordinary_relations_retained':27,'ordinary_variables_retained':20547,'new_variables':0,'new_ordinary_constraints':0,
 'new_ordinary_relations':0,'requires_full_initial_path_propagation':True,'initialized_at_construction':False,
 'event_policy':'drain ordinary FIFO; then one dirty even row; domain writes schedule ordinary neighbors and owning row',
 'failure_namespace':'ordinary nc+rowIndex denotes a necessary_even_row_path, not an ordinary table ID',
 'persistent_path_supports':False}
epilogue+=' c.pathLeft13='+json.dumps(metadata,separators=(',',':'))+';\n'
epilogue+=" c.pathLeft13.generator_sha256=sha(__filename);pathRuntime.attach(c);return c;\n}\n"
epilogue+="function validate(data,rows,rotation){return require('../../headed_left13/head_model.js').validate(data,rows,rotation);}\n"
epilogue+="module.exports={...base,build,validate,pathRuntime};\n"
(ROOT/'path_reference.js').write_text(prologue+api+epilogue)
restore=(SPATIAL/'charged_left13/restore.js').read_text()
assert restore.count("require('./engine_api.js')")==1
(ROOT/'path_restore.js').write_text(restore.replace("require('./engine_api.js')","require('./path_reference.js')"))
outputs=['path_mapping.hpp','path_engine.cpp','path_reference.js','path_restore.js']
record={'status':'GENERATED_UNCOMPILED_UNSEARCHED','generator_sha256':sha(__file__),
        'inputs':{str(p):h for p,h in pins.items()},'outputs':{name:sha(ROOT/name) for name in outputs},
        'included_sources':{name:sha(ROOT/name) for name in ['path_methods.inc','path_runtime.js','path_filter.js']},
        'native_transport_unchanged':True,'new_physical_equations':False,'new_propagation_events':114,
        'production_model_or_cursor_modified':False,'ordinary_model_prefix_required':{'variables':20547,'constraints':14279,'relations':27}}
(ROOT/'GENERATED.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({'status':record['status'],'outputs':record['outputs']}))
