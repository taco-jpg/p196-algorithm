"""Generate center2-specific exact finite fiber/graph gates from earlier generic positive certificate templates, renamed to avoid namespace collisions. All generated sources require Lean checks."""
from pathlib import Path
p=Path(__file__).resolve().parent
fiber=(p/'gen-head1-fiber-lean.py').read_text();fiber=fiber.replace('head1-fiber-data.json','center2-fiber-data.json').replace('head1-fiber-modules.txt','center2-fiber-modules.txt').replace('Head1FullData','Center2Data').replace('Head1Fiber','Center2Fiber').replace('fullHead29','c2Min').replace('fullHeadTr','c2Tr').replace('223*29','223*145').replace('Fin 29','Fin 145').replace('0<29','0<145').replace('fullProfile','center2Profile').replace('fullFiber','center2Fiber').replace('full_fiber','center2_fiber')
exec(compile(fiber,str(p/'gen-center2-fiber-graphs.py'),'exec'))
graph=(p/'gen-full-hybrid-graphs.py').read_text();graph=graph.replace('full-hybrid-data.json','center2-cofinal-rank-data.json').replace('full-hybrid-graph-modules.txt','center2-graph-modules.txt').replace('Head1FiberData','Center2FiberData').replace('223*29','223*145').replace('fullProfile','center2Profile').replace("P='Hybrid'+kind.title();V='hybrid'+kind.title()","P='Center2Graph'+kind.title();V='center2Graph'+kind.title()")
exec(compile(graph,str(p/'gen-center2-fiber-graphs.py'),'exec'))
