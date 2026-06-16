%% lmcs.cls — Faithful approximation of the LMCS
%%            (Logical Methods in Computer Science) LaTeX class.
%%            Matches the LMCS author interface and visual style.
%%            Replace with the official class when available.

\NeedsTeXFormat{LaTeX2e}[1995/12/01]
\ProvidesClass{lmcs}[2024/06/01 Logical Methods in Computer Science (approximation)]

%% Options
\DeclareOption{a4paper}{\PassOptionsToClass{a4paper}{article}}
\DeclareOption{letterpaper}{\PassOptionsToClass{letterpaper}{article}}
\DeclareOption*{\PassOptionsToClass{\CurrentOption}{article}}
\ProcessOptions\relax

\LoadClass[11pt,a4paper]{article}

%% ---- Packages -----------------------------------------------
\RequirePackage[a4paper,top=2.5cm,bottom=3cm,left=2.5cm,right=2.5cm]{geometry}
\RequirePackage{amsmath,amssymb,amsthm}
\RequirePackage{graphicx}
\RequirePackage{url}
\RequirePackage{microtype}
\RequirePackage{xcolor}
\RequirePackage{fancyhdr}
\RequirePackage{etoolbox}

%% ---- natbib: author-year, round brackets -------------------
\RequirePackage[round,authoryear,sort&compress]{natbib}

%% ---- Internal storage --------------------------------------
\newcommand{\@shorttitle}{}
\newcommand{\@address}{}
\newcommand{\@authoremail}{}
\newcommand{\@keywords}{}
\newcommand{\@titlecomment}{}

%% ---- Author metadata commands (LMCS interface) -------------
\renewcommand{\author}[1]{\gdef\@author{#1}}
\newcommand{\address}[1]{\gdef\@address{#1}}
\newcommand{\email}[1]{\gdef\@authoremail{#1}}
\newcommand{\keywords}[1]{\gdef\@keywords{#1}}
\newcommand{\titlecomment}[1]{\gdef\@titlecomment{#1}}
\newcommand{\copyrightnotice}[1]{}  % ignored in preprint

%% ---- Title command with optional short title ---------------
\let\origtitle\title
\renewcommand{\title}[2][]{\gdef\@shorttitle{#1}\gdef\@title{#2}}

%% ---- Page style --------------------------------------------
\pagestyle{fancy}
\fancyhf{}
\fancyhead[LE]{\small\scshape Logical Methods in Computer Science}
\fancyhead[RO]{\small\itshape
  \ifx\@shorttitle\empty\@title\else\@shorttitle\fi}
\fancyfoot[C]{\small\thepage}
\renewcommand{\headrulewidth}{0.4pt}
\fancypagestyle{plain}{%
  \fancyhf{}
  \fancyfoot[C]{\small\thepage}
  \renewcommand{\headrulewidth}{0pt}
}

%% ---- Maketitle ---------------------------------------------
\renewcommand{\maketitle}{%
  \thispagestyle{plain}%
  \begin{center}
    \vspace*{0.5cm}
    {\Large\bfseries\@title\par}
    \vskip 1em
    {\large\@author\par}
    \vskip 0.3em
    \ifx\@address\empty\else
      {\small\itshape\@address\par}
    \fi
    \ifx\@authoremail\empty\else
      {\small\textit{e-mail}: \texttt{\@authoremail}\par}
    \fi
    \ifx\@titlecomment\empty\else
      \vskip 0.3em{\small\@titlecomment\par}
    \fi
  \end{center}
  \vskip 1em
  \ifx\@keywords\empty\else
    {\noindent\small\textit{Key words and phrases:}\ \@keywords\par}
    \vskip 0.5em
  \fi
}

%% ---- Abstract ----------------------------------------------
\renewenvironment{abstract}{%
  \vskip 0.5em
  \noindent\textbf{Abstract.}\quad\ignorespaces
}{%
  \par\vskip 1em
}

%% ---- Acknowledgments ---------------------------------------
\newenvironment{acks}{%
  \section*{Acknowledgements}%
  \noindent
}{}

%% ---- Theorem environments (LMCS style) ---------------------
\theoremstyle{plain}
\newtheorem{theorem}{Theorem}[section]
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{corollary}[theorem]{Corollary}
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{conjecture}[theorem]{Conjecture}

\theoremstyle{definition}
\newtheorem{definition}[theorem]{Definition}
\newtheorem{example}[theorem]{Example}
\newtheorem{notation}[theorem]{Notation}

\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
\newtheorem{note}[theorem]{Note}

%% ---- Section style -----------------------------------------
\RequirePackage{titlesec}
\titleformat{\section}{\large\bfseries\scshape}{\thesection.}{0.5em}{}
\titleformat{\subsection}{\normalsize\bfseries}{\thesubsection.}{0.5em}{}
\titleformat{\subsubsection}{\normalsize\itshape}{\thesubsubsection.}{0.5em}{}

%% ---- Bibliography ------------------------------------------
%% LMCS uses a custom bst equivalent to plainnat author-year.
\bibliographystyle{plainnat}

%% ---- Misc --------------------------------------------------
\setlength{\parskip}{3pt}
\setlength{\parindent}{1.5em}
\linespread{1.05}
\emergencystretch=4em
