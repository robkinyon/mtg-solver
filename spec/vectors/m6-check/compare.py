from pathlib import Path
import json,subprocess,sys
folder=Path(__file__).resolve().parent
for case,(decks,seed,lean,reference) in json.loads((folder/'cases.json').read_text()).items():
    a,b=[','.join(f'{name}={count}' for name,count in d.items()) for d in decks]
    for game in [i for i,(x,y) in enumerate(zip(lean,reference)) if x!=y and case!='93']:
        print('case',case,'game',game,flush=True)
        run=subprocess.run([sys.argv[1],'play','--cards',folder/(case+'.toml'),'--deck-a',a,'--deck-b',b,
             '--seed',seed,'--games',str(game+1)],text=True,check=True,capture_output=True)
        if run.stderr:
            print('\n'.join(line.split(' ',1)[1] for line in run.stderr.splitlines() if line.startswith(str(game)+' ')))
        else:
            print(run.stdout.strip())
