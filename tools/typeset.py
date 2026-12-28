"""Typeset the five notes as one paper, leaving the exact code adjacent."""
from pathlib import Path
import re
W=Path(__file__).resolve().parent
paper=(W.parent/"paper")
dest=paper/"JointTest.tex"
pub=["Proof","Mixed","Gram","Poisson","Arithmetic"]
titles=["Joint test for simple and double zeros","Mixed moments at the zeros","Detector Gram matrix","A Poisson derivation","Rational arithmetic"]
pre=r"""\documentclass[a4paper,11pt]{article}
\pdfinfoomitdate=1
\pdftrailerid{}
\usepackage[margin=25mm,top=24mm,bottom=25mm,headheight=14pt,headsep=16pt]{geometry}
\usepackage[T1]{fontenc}
\usepackage{amsmath,mathtools}
\usepackage{newtxtext,newtxmath,microtype}
\usepackage{graphicx,booktabs,xcolor,fancyhdr,enumitem,titlesec,needspace}
\definecolor{ink}{HTML}{152841}
\definecolor{accent}{HTML}{00695F}
\usepackage[colorlinks=true,linkcolor=accent,urlcolor=accent,bookmarksopen=true,
 pdfauthor={Cheng Huang},
 pdftitle={A joint test for simple and double zeros of the Riemann zeta function},
 pdfsubject={Simple and double zeros under RH. Joint derivative moments and a formal lower bound.}]{hyperref}
\setlength\parindent{0pt}
\setlength\parskip{4.3pt plus 1pt minus .8pt}
\setlength\emergencystretch{2.2em}
\setlength{\jot}{4pt}
\linespread{1.045}
\pagestyle{fancy}
\fancyhf{}
\fancyhead[L]{\small\itshape\color{ink}\runninghead}
\fancyhead[R]{\sffamily\footnotesize\color{accent}CHENG HUANG \quad $\cdot$ \quad ASSUMING RH}
\fancyfoot[C]{\small\color{ink}\thepage}
\renewcommand{\headrulewidth}{0.3pt}
\newcommand{\runninghead}{}
\titleformat{\section}{\fontsize{15}{17}\selectfont\bfseries\color{ink}}{}{0pt}{}
\titleformat{\subsection}{\fontsize{12.6}{15}\selectfont\bfseries\color{ink}}{}{0pt}{}
\titlespacing*{\section}{0pt}{14pt plus 3pt minus 2pt}{4pt}
\titlespacing*{\subsection}{0pt}{10pt plus 3pt minus 2pt}{3pt}
\setlist[itemize]{leftmargin=1.6em,itemsep=3pt,topsep=4pt,parsep=0pt,label=\textcolor{accent}{\small\textbullet}}
\raggedbottom
\clubpenalty=8000
\widowpenalty=8000
\displaywidowpenalty=8000
\newsavebox{\mathstore}
\newcommand{\displayfit}[3]{%
  \sbox{\mathstore}{$\displaystyle #3$}%
  \ifdim\wd\mathstore>#2\linewidth
    \typeout{RESIZE #1 \the\wd\mathstore / \the\linewidth}%
    \resizebox{#2\linewidth}{!}{\usebox{\mathstore}}%
  \else\usebox{\mathstore}\fi}
\begin{document}
\thispagestyle{plain}
"""
pieces=[pre]
links={}
label_re=re.compile(r'\[([^\]]+)\]\(([^)]+)\)')
def prose(t):
    # Match links and emphasis as units before escaping ordinary punctuation.
    def ordinary(s):
        s=re.sub(r'([#&%_{}])',r'\\\1',s)
        return s.replace("§",r"\S{}").replace("–","--").replace("’","'")
    def link(m):
        name,url=m.groups()
        name=inline(name)
        if url.startswith("http"):
            return r'\href{'+url.replace('%',r'\%')+'}{'+name+'}'
        st=Path(url).stem
        if st in pub:
            return r'\hyperlink{'+st+'}{'+name+'}'
        if st=='README': return r'\hyperlink{status}{'+name+'}'
        return r'\textcolor{accent}{'+name+'}'
    rx=r'(\[[^\]]*\]\([^)]+\)|\*\*[^*]+\*\*|\*[^*]+\*|'+chr(96)+r'[^'+chr(96)+']+'+chr(96)+')'
    chunks=re.split(rx,t)
    ans=[]
    for i,s in enumerate(chunks):
        if i%2==0: ans.append(ordinary(s))
        elif s.startswith('['): ans.append(link(label_re.match(s)))
        elif s.startswith('**'): ans.append(r'\textbf{'+inline(s[2:-2])+'}')
        elif s.startswith('*'): ans.append(r'\emph{'+inline(s[1:-1])+'}')
        else: ans.append(r'\texttt{'+ordinary(s[1:-1])+'}')
    return ''.join(ans)
def inline(s):
    return '$'.join(prose(x) if not i%2 else x for i,x in enumerate(s.split('$')))
for k,name in enumerate(pub,1):
    md=(paper/(name+'.md')).read_text(encoding='utf8').strip()
    title,md=md[2:].split('\n',1)
    md=md.lstrip().removeprefix('**Cheng Huang**').lstrip()
    title={"Mixed":"Mixed moments for the first two zeta derivatives","Gram":"The Gram matrix for two derivative orders","Poisson":"The Gram matrix by Poisson summation"}.get(name,title)
    if k>1:pieces.append(r"\clearpage")
    pieces.append(r'\renewcommand{\runninghead}{'+titles[k-1]+r'}')
    pieces.append(r'\hypertarget{'+name+r'}{}\pdfbookmark[0]{'+title+r'}{outline'+name+'}')
    pieces.append(r'{\sffamily\bfseries\small\color{accent}'+('ANALYTIC NUMBER THEORY' if k==1 else 'SUPPORTING NOTE '+str(k-1))+r'\par}')
    if k==1:
        pieces.append(r"""{\fontsize{22}{24}\selectfont\color{ink}\bfseries A joint test for simple and double zeros\\
of the Riemann zeta function\par}
{\large\itshape Cheng Huang\par}
\vspace{.3em}
\hypertarget{status}{}\textbf{Lower bound under RH.}
We combine seven rows using $\zeta''$ with fifteen rows using $\zeta'$.
A rational certificate gives a lower bound of $97.9007072333\%$ for the proportion of zeros
of multiplicity at most two, counted with multiplicity. The Lean theorem \texttt{Joint979.under\_RH} takes
RH as a hypothesis. The finite arithmetic can also be checked independently.
\par
{\small\hyperlink{Mixed}{Mixed moments}\enspace$\cdot$\enspace\hyperlink{Gram}{Gram matrix}\enspace$\cdot$\enspace
\hyperlink{Poisson}{Poisson derivation}\enspace$\cdot$\enspace\hyperlink{Arithmetic}{Arithmetic}\par}
\vspace{5pt}{\color{accent}\hrule height .65pt}\par""")
        md=re.sub(r"^\s*\*\*Research draft\.\*\*[^\n]*\n","",md)
    else:
        pieces.append(r'{\fontsize{19}{22}\selectfont\color{ink}\bfseries '+inline(title)+r'\par}\vspace{3pt}')
    md=md.strip()
    groups=md.split("$$")
    assert len(groups)%2==1
    seq=0
    for j,block in enumerate(groups):
        if j%2:
            seq+=1
            key=name+str(seq)
            form=block.strip().replace(r'\begin{split}',r'\begin{aligned}').replace(r'\end{split}',r'\end{aligned}')
            tags=re.findall(r'\\tag\{[^}]+\}',form)
            form=re.sub(r'\\tag\{[^}]+\}','',form).strip()
            assert len(tags)<=1
            if key=="Proof20":
                form=r'\begin{aligned}'+form.replace('c=',r'c&=').replace(r'\ \ge',r'\\[3pt]&\ge')+r'\end{aligned}'
            if key=="Mixed11":
                form=r'\begin{gathered}'+form.replace(r'\quad'+'\n C_1',r'\\ C_1')+r'\end{gathered}'
            if key=="Gram2":
                form=r'\begin{gathered}'+form.replace(r'\quad \widehat f',r'\\ \widehat f')+r'\end{gathered}'
            if key=="Gram3":
                form=r'\begin{gathered}'+form.replace(r'\quad'+'\n N_s',r'\\ N_s')+r'\end{gathered}'
            pieces.append(r'\begin{equation*}\displayfit{'+key+r'}{'+('.905' if tags else '.996')+r'}{%'+'\n'+form+'\n'+r'}'+''.join(tags)+r'\end{equation*}')
            continue
        ls=block.strip().splitlines()
        pos=0
        while pos<len(ls):
            line=ls[pos].strip()
            pos+=1
            if not line:
                pieces.append('')
            elif line.startswith('## '):
                if name=='Mixed' and line.startswith('## 6.'):pieces.append(r'\clearpage')
                pieces.append(r'\Needspace{5\baselineskip}\section*{'+inline(line[3:])+'}')
            elif line.startswith('### '):
                pieces.append(r'\Needspace{4\baselineskip}\subsection*{'+inline(line[4:])+'}')
            elif line.startswith('|'):
                cur=[line]
                while pos<len(ls) and ls[pos].startswith('|'):
                    cur.append(ls[pos])
                    pos+=1
                spec="cclc" if name=="Proof" else "ccc"
                pieces.append(r'\begin{center}\renewcommand\arraystretch{1.22}\begin{tabular}{'+spec+r'}\toprule')
                for q,l in enumerate(cur):
                    if q==1:
                        pieces.append(r'\midrule')
                        continue
                    cols=l.strip().strip('|').split('|')
                    assert len(cols)==len(spec)
                    pieces.append(' & '.join(inline(co.strip()) for co in cols)+r'\\')
                pieces.append(r'\bottomrule\end{tabular}\end{center}')
            elif line.startswith('* '):
                pieces.extend((r'\begin{itemize}',r'\item '+inline(line[2:])))
                while pos<len(ls) and ls[pos].startswith('* '):
                    pieces.append(r'\item '+inline(ls[pos][2:]))
                    pos+=1
                pieces.append(r'\end{itemize}')
            else:
                pieces.append(inline(line))
    if name=="Proof":
        pieces.append(r"""
\subsection*{Sources and reproducibility}
The equation numbers in each supporting note are local to that note. The Poisson
derivation continues the numbering of the Gram note. The source directory includes
the rational data and the standalone command \texttt{python -B verification/check.py}.
\begin{itemize}
\item D.~A. Goldston and S.~M. Gonek.
\href{https://arxiv.org/abs/math/0511092}{A note on $S(T)$ and the zeros of the Riemann zeta-function}.
See Lemma 1 for the explicit formula.
\item W. Heap, J. Li and J. Zhao.
\href{https://doi.org/10.2140/ant.2022.16.1589}{Lower bounds for discrete negative moments of the Riemann zeta function}.
Algebra \& Number Theory \textbf{16} (2022), Theorem 5.
The \href{https://arxiv.org/abs/2003.09368}{preprint} uses different numbering.
\item K.~M. Knausgård.
\href{https://github.com/josusanmartin/riemann/blob/b1a98d615a8cc9d7a3e9da20b4d31ad3701d141b/submissions/knausgard-rh-wave2-stva217-k30-s33-simple-or-double/proof/Solution.lean}{STVA217 simple-or-double proof in Lean}, 25 December 2026.
Our approach uses its local inequalities and analytic framework.
\item Y. Xu. \href{https://arxiv.org/abs/2611.34546v3}{Simple zeros of the Riemann zeta-function:
a local multiplicity test and long mixed moments}. See Lemma 2.5 and Theorem 5.1.
\end{itemize}
""")
pieces.append(r'\end{document}')
out='\n'.join(pieces)+'\n'
dest.write_text(out,encoding='utf8',newline='\n')
