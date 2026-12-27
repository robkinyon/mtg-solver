from pathlib import Path
import json,subprocess,sys
folder=Path(__file__).resolve().parent
for case,(decks,seed,lean,reference) in json.loads((folder/'cases.json').read_text()).items():
    if case != '93': continue
    a,b=[','.join(f'{name}={count}' for name,count in d.items()) for d in decks]
    got=subprocess.check_output([sys.argv[1],'play','--cards',folder/(case+'.toml'),'--deck-a',a,'--deck-b',b,
         '--seed',seed,'--games','16'],text=True).strip()
    print(got)
    print(case,'differs from Lean:',[i for i,(a,b) in enumerate(zip(got,lean)) if a!=b],
          'differs from reference:',[i for i,(a,b) in enumerate(zip(got,reference)) if a!=b])
