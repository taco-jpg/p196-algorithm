from pathlib import Path
s=Path('evolve.cpp').read_text()
s=s.replace('if(j==k-1&&rng()%2==0){r.c=rng()%2?-1:s/2;break;}','if(false){break;}').replace('if(!canon(r)||!tested.insert(key(r)).second)continue;','if(!canon(r)||r.pos.front()==0||r.pos.back()+4==int(r.q.size())||!tested.insert(key(r)).second)continue;').replace('steps++;for(int i=0;i<k;i++)','steps++;if(r.pos.front()==0||r.pos.back()+4==int(r.q.size()))break;for(int i=0;i<k;i++)')
Path('evolve_internal.cpp').write_text(s)
